module

public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Ring.RingNF

public section

variable (d : ℕ) (hd : d ≥ 1)
--The dimension of the matrices

@[simp]
def tropmul
/-This is the maxtropical multiplication of integer matrices. Our definition of this
operation requires that the matrices have positive dimension. This might be avoidable
with some cleverness.-/
    {d : ℕ} {hd : d ≥ 1} (A B : (Matrix (Fin d) (Fin d) ℤ))
        : (Matrix (Fin d) (Fin d) ℤ) := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    intro i j
    let f : (k : Fin d) → ℤ := by
        intro k
        exact (A i k) + (B k j)
    let values := (Finset.univ : Finset (Fin d)).image f
    replace hne : values.Nonempty := Finset.Nonempty.image hne f
    exact values.max' hne

lemma max_is_attained {d : ℕ} {hd : d ≥ 1} (f : Fin d → ℤ) : ∃ j : Fin d, f j =
    ((Finset.univ : Finset (Fin d)).image f).max'
    (Finset.Nonempty.image (Finset.univ_nonempty_iff.mpr
    (Fin.pos_iff_nonempty.mp hd)) f) := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    have h_witness (s : Finset (Fin d)) : (hs : s.Nonempty) → ∃ k : s,
    (s.image f).max' (Finset.Nonempty.image hs f) = f k := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih =>
        · rw [Finset.cons_eq_insert i s hi]
          intro hsi
          by_cases hs' : s.Nonempty
          · obtain ⟨k, hk⟩ := ih hs'
            have h1 : (Finset.image f s).Nonempty := Finset.Nonempty.image hs' f
            by_cases h_ineq : f i ≥ Finset.max' (Finset.image f s) h1
            · refine ⟨⟨i, Finset.mem_insert_self i s⟩, ?_⟩
              rw [@Finset.max'_eq_iff]
              constructor
              · refine Finset.mem_image.mpr ?_
                use i
                simp
              · intro b hb
                have : b ∈ (Finset.image f s) ∨ b = f i := by
                    grind
                rcases this with this1 | this2
                · grind only [Finset.le_max' (Finset.image f s) b this1]
                · lia
            · refine ⟨⟨k.val, Finset.mem_insert_of_mem k.property⟩, ?_⟩
              rw [@Finset.max'_eq_iff]
              constructor
              · refine Finset.mem_image.mpr ?_
                use k
                simp
              · intro b hb
                have : b ∈ (Finset.image f s) ∨ b = f i := by
                    grind
                rcases this with this1 | this2
                · grind only [Finset.le_max' (Finset.image f s) b this1]
                · lia
          have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst s
          refine ⟨⟨i, Finset.mem_insert_self i ∅⟩, ?_⟩
          simp
    have huniv : (Finset.univ : Finset (Fin d)).Nonempty := by
        refine ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩, Finset.mem_univ _⟩
    obtain ⟨k, hk⟩ := h_witness Finset.univ huniv
    grind

def finMax {d : ℕ} (hd : d ≥ 1) (f : Fin d → ℤ) : ℤ :=
    ((Finset.univ : Finset (Fin d)).image f).max'
      (Finset.Nonempty.image
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) f)

lemma finMax_attained {d : ℕ} (hd : d ≥ 1) (f : Fin d → ℤ) :
    ∃ i : Fin d, f i = finMax hd f := by
    change ∃ i : Fin d, f i =
      ((Finset.univ : Finset (Fin d)).image f).max'
        (Finset.Nonempty.image
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) f)
    exact max_is_attained f (hd := hd)

lemma finMax_ge {d : ℕ} (hd : d ≥ 1) (f : Fin d → ℤ) (i : Fin d) :
    finMax hd f ≥ f i := by
    unfold finMax
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma finMax_add_right {d : ℕ} (hd : d ≥ 1)
    (f : Fin d → ℤ) (c : ℤ) :
    finMax hd f + c = finMax hd (fun i => f i + c) := by
    apply ge_antisymm
    · obtain ⟨i, hi⟩ := finMax_attained hd (fun i => f i + c)
      calc
        finMax hd f + c ≥ f i + c := Int.add_le_add_right (finMax_ge hd f i) c
        _ = finMax hd (fun i => f i + c) := hi
    · obtain ⟨i, hi⟩ := finMax_attained hd f
      calc
        finMax hd (fun i => f i + c) ≥ f i + c := finMax_ge hd _ i
        _ = finMax hd f + c := by rw [hi]

lemma finMax_add_left {d : ℕ} (hd : d ≥ 1)
    (f : Fin d → ℤ) (c : ℤ) :
    c + finMax hd f = finMax hd (fun i => c + f i) := by
    calc
      c + finMax hd f = finMax hd f + c := by omega
      _ = finMax hd (fun i => f i + c) := finMax_add_right hd f c
      _ = finMax hd (fun i => c + f i) := by
        congr 1
        funext i
        omega

lemma finMax_swap {d : ℕ} (hd : d ≥ 1)
    (f : Fin d → Fin d → ℤ) :
    finMax hd (fun i => finMax hd (f i)) =
      finMax hd (fun j => finMax hd (fun i => f i j)) := by
    apply ge_antisymm
    · obtain ⟨j, hj⟩ := finMax_attained hd (fun j => finMax hd (fun i => f i j))
      obtain ⟨i, hi⟩ := finMax_attained hd (fun i => f i j)
      calc
        finMax hd (fun i => finMax hd (f i)) ≥ finMax hd (f i) :=
          finMax_ge hd _ i
        _ ≥ f i j := finMax_ge hd _ j
        _ = finMax hd (fun j => finMax hd (fun i => f i j)) := by rw [hi, hj]
    · obtain ⟨i, hi⟩ := finMax_attained hd (fun i => finMax hd (f i))
      obtain ⟨j, hj⟩ := finMax_attained hd (f i)
      calc
        finMax hd (fun j => finMax hd (fun i => f i j)) ≥
            finMax hd (fun i => f i j) :=
          finMax_ge hd (fun x => finMax hd (fun y => f y x)) j
        _ ≥ f i j := finMax_ge hd (fun i ↦ f i j) i
        _ = finMax hd (fun i => finMax hd (f i)) := by
          calc
            f i j = finMax hd (f i) := hj
            _ = finMax hd (fun i => finMax hd (f i)) := hi

lemma tropmul_assoc {d : ℕ} {hd : d ≥ 1} (A B C : (Matrix (Fin d) (Fin d) ℤ)) :
    tropmul (hd := hd) (tropmul (hd := hd) A B) C
    = tropmul (hd := hd) A (tropmul (hd := hd) B C) := by
    ext i j
    change finMax hd
        (fun k => finMax hd (fun l => A i l + B l k) + C k j) =
      finMax hd (fun l => A i l + finMax hd (fun k => B l k + C k j))
    calc
      finMax hd (fun k => finMax hd (fun l => A i l + B l k) + C k j)
          = finMax hd (fun k => finMax hd (fun l => A i l + B l k + C k j)) := by
            congr 1
            funext k
            exact finMax_add_right hd (fun l => A i l + B l k) (C k j)
      _ = finMax hd (fun l => finMax hd (fun k => A i l + B l k + C k j)) :=
            finMax_swap hd (fun k l => A i l + B l k + C k j)
      _ = finMax hd (fun l => A i l + finMax hd (fun k => B l k + C k j)) := by
            congr 1
            funext l
            calc
              finMax hd (fun k => A i l + B l k + C k j) =
                  finMax hd (fun k => A i l + (B l k + C k j)) := by
                    congr 1
                    funext k
                    omega
              _ = A i l + finMax hd (fun k => B l k + C k j) :=
                    (finMax_add_left hd (fun k => B l k + C k j) (A i l)).symm

@[simp]
def mu
/-This map converts a nonempty list of matrices in Gamma into their tropmul product.
This can be extended to include the empty list, but this would require introducing
+∞ into $ℤ$ so we could define mu [] to be the "tropical identity matrix" (i.e.
0 along the diagonal, +∞ everywhere else.)
However, we're trying to avoid introducing extra types that we'll have to convert
between later. See the explanation at the top of this document.-/
{d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} :
    (w : List {A // A ∈ Gamma}) → (hw : w ≠ []) →
    (Matrix (Fin d) (Fin d) ℤ) := by
    intro w hw
    induction w, hw using List.recOnNeNil with
    | singleton a =>
    · exact a.val
    | cons a x hx ih =>
    · exact tropmul (hd := hd) a ih

lemma mu_singleton {d : ℕ} {hd : d ≥ 1}
    {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} (a : {A // A ∈ Gamma}) :
    mu (hd := hd) [a] (List.cons_ne_nil a []) = a.val := by
  unfold mu
  change List.recNeNil (fun x => x.val)
      (fun x xs hxs ih => tropmul (hd := hd) x ih) [a] _ = a.val
  rw [List.recNeNil_singleton a]

lemma mu_cons {d : ℕ} {hd : d ≥ 1}
    {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
    (a : {A // A ∈ Gamma}) (xs : List {A // A ∈ Gamma}) (hxs : xs ≠ []) :
    mu (hd := hd) (a :: xs) (List.cons_ne_nil a xs) =
      tropmul (hd := hd) a (mu (hd := hd) xs hxs) := by
  unfold mu
  change List.recNeNil (fun x => x.val)
      (fun x xs hxs ih => tropmul (hd := hd) x ih) (a :: xs) _ =
        tropmul (hd := hd) a (mu (hd := hd) xs hxs)
  rw [List.recNeNil_cons a xs hxs]
  rfl

lemma mu_morphism
/-This asserts that mu is a morphism in the sense of being multiplicative with respect
to the append operation on lists.-/
{d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
(w x : List {A // A ∈ Gamma}) (hw : w ≠ []) (hx : x ≠ []) : mu (hd := hd) (w ++ x)
        (List.append_ne_nil_of_left_ne_nil hw x)
        = tropmul (hd := hd) (mu (hd := hd) w hw) (mu (hd := hd) x hx) := by
    induction w, hw using List.recOnNeNil with
    | singleton a =>
      simp only [List.singleton_append, mu_cons a x hx, mu_singleton]
    | cons a ws hws ih =>
      change mu (hd := hd) (a :: (ws ++ x)) _ =
        tropmul (hd := hd) (mu (hd := hd) (a :: ws) _) (mu (hd := hd) x hx)
      rw [mu_cons a (ws ++ x) (List.append_ne_nil_of_left_ne_nil hws x)]
      rw [ih]
      rw [mu_cons a ws hws]
      exact (tropmul_assoc (hd := hd) a (mu (hd := hd) ws hws)
        (mu (hd := hd) x hx)).symm

@[simp]
def tropsmul
/-This is the tropical scalar multiplication operation.-/
  {d : ℕ} (r : ℤ) (A : Matrix (Fin d) (Fin d) ℤ)
  : Matrix (Fin d) (Fin d) ℤ := by
  intro i j
  exact r + A i j

lemma tropsmul_assoc
/-An associative law for tropsmul over tropmul, analogous to how scalar multiplication associates
with matrix multiplication.
-/
{d : ℕ} {hd : d ≥ 1} (A B : Matrix (Fin d) (Fin d) ℤ) (r : ℤ) :
tropsmul r (tropmul (hd := hd) A B) = tropmul (hd := hd) (tropsmul r A) B := by
  ext i j
  let f : Fin d → ℤ := fun k => A i k + B k j
  calc
    tropsmul r (tropmul (hd := hd) A B) i j =
        r + finMax hd f := by
          simp [tropsmul, tropmul, finMax, f]
    _ = finMax hd (fun k => r + f k) := finMax_add_left hd f r
    _ = finMax hd (fun k => (r + A i k) + B k j) := by
      congr 1
      funext k
      simp [f]
      omega
    _ = tropmul (hd := hd) (tropsmul r A) B i j := by
      simp [tropmul, tropsmul, finMax]

@[simp]
def proj_equivalence
/-Given matrices A, B, this says that B = r + A, which is essentially tropical scalar multiplication
by r.-/
  {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) (r : ℤ) : Prop :=
  B = tropsmul r A

instance instDecidableProjEquivalence {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℤ) (r : ℤ) :
    Decidable (proj_equivalence A B r) := inferInstanceAs
      (Decidable (B = tropsmul r A))

abbrev base {hd : d ≥ 1} : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩

@[simp]
def pi_map
  {d : ℕ} {hd : d ≥ 1} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ := by
  let base : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  exact fun i => fun j => A i j - A base base

lemma pi_equiv_characterization {d : ℕ} {hd : d ≥ 1} (A B : Matrix (Fin d) (Fin d) ℤ) :
  pi_map (hd := hd) A = pi_map (hd := hd) B ↔ ∀ i j : Fin d, A i j - A
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  = B i j - B ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩ := by
  let base : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  have hA : ∀ i' j' : Fin d, A i' j' - A base base
    = pi_map (hd := hd) A i' j' := by
    rw [pi_map]
    intro i' j'
    grind only
  have hB : ∀ i' j' : Fin d, B i' j' - B base base
    = pi_map (hd := hd) B i' j' := by
    rw [pi_map]
    intro i' j'
    grind only
  constructor
  · intro h i j
    rw [hA, hB, h]
  intro h
  ext i j
  rw [← hA, ← hB, ← h]


lemma seeing_proj_equivalence_through_pi_map
  {d : ℕ} {hd : d ≥ 1} (A B : Matrix (Fin d) (Fin d) ℤ) : (∃ r : ℤ, B = tropsmul r A)
  ↔ pi_map (hd := hd) A = pi_map (hd := hd) B := by
  constructor
  · intro _1
    obtain ⟨r, hr⟩ := _1
    ext i j
    rw [hr]
    simp
  intro h
  let base : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  let r := B base base - A base base
  use r
  replace h : ∀ i j : Fin d, A i j - A base base = B i j - B base base := by
    intro i j
    grind only [pi_equiv_characterization]
  ext i j
  replace h : A i j - A base base = B i j - B base base := by
    exact Int.add_left_cancel (congrArg (HAdd.hAdd (A base base)) (h i j))
  calc
    B i j = (B i j - B base base) + (B base base - A base base) + A base base :=
      by simp
    _ = (A i j - A base base) + (B base base - A base base) + A base base := by
      rw [h]
    _ = (A i j - A base base) + r + A base base := by
      simp only [add_left_inj, add_right_inj]; exact (Int.sub_left_inj (A base base)).mpr rfl
    _ = A i j + r := by ring
    _ = tropsmul r A i j := by rw [tropsmul, add_comm]

@[simp]
def IsBoundedBy {d : ℕ} (Gamma : Finset (Matrix (Fin d) (Fin d) ℤ))
  (M : ℕ) : Prop := ∀ A : Gamma, ∀ i j : Fin d, abs (A.val i j) ≤ M

lemma tropmul_witness {d : ℕ} {hd : d ≥ 1} (A B : Matrix (Fin d) (Fin d) ℤ)
  (i j : Fin d) :
  ∃ k : Fin d, tropmul (hd := hd) A B i j = A i k + B k j := by
  simp only [tropmul]
  let f : Fin d → ℤ := fun x ↦ A i x + B x j
  have : (Finset.image f Finset.univ).Nonempty := by
    refine Finset.Nonempty.image ?_ f
    refine Finset.univ_nonempty_iff.mpr ?_
    exact Fin.pos_iff_nonempty.mp hd
  replace : ∃ y : Fin d, f y = (Finset.image f Finset.univ).max' this := by
    apply max_is_attained f
    · exact hd
  grind only

lemma tropmul'_ge {d : ℕ} {hd : d ≥ 1} (A B : Matrix (Fin d) (Fin d) ℤ)
  (i j k : Fin d) : tropmul (hd := hd) A B i j ≥ A i k + B k j := by
  simp only [tropmul]
  apply Finset.le_max'
  refine Finset.mem_image.mpr ?_
  use k
  constructor
  · exact Finset.mem_univ k
  rfl

lemma list_decomp_lemma {alpha : Type*} (w : List alpha)
(n : ℕ) :
    w = (w.splitAt n).1 ++ (w.splitAt n).2 := by
    ext i x
    grind

lemma bound_on_proj_equiv_classes {d : ℕ} {hd : d ≥ 1}
{Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} {M : ℕ} {hBound : IsBoundedBy Gamma M} :
  (w : List {A // A ∈ Gamma}) → (hw : w ≠ []) → ∀ i j i' j' : Fin d,
  abs ((mu (hd := hd) w hw) i j - (mu (hd := hd) w hw) i' j') ≤ 4 * M := by
  simp only [IsBoundedBy, Subtype.forall] at hBound
  intro w hw i j i' j'
  by_cases h1 : w.length = 1
  · obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp h1
    have : mu (hd := hd) w hw = g := by
      calc
        mu (hd := hd) w hw = mu (hd := hd) [g] (List.cons_ne_nil g []) := by congr
        _ = g.val := mu_singleton g
    calc
      abs ((mu (hd := hd) w hw) i j - (mu (hd := hd) w hw) i' j')
        = abs ((g.val i j) - (g.val i' j')) := by
        congr
        · exact Int.neg_inj.mp (congrArg Neg.neg (congrFun (congrFun this i) j))
        exact Int.neg_inj.mp (congrArg Neg.neg (congrFun (congrFun this i') j'))
      _ ≤ abs (g.val i j) + abs (g.val i' j') := by
        grind
      _ ≤ M + M := Int.add_le_add (hBound g (Finset.coe_mem g) i j)
          (hBound g (Finset.coe_mem g) i' j')
      _ = 2 * M := Eq.symm (Int.two_mul ↑M)
      _ ≤ 4 * M := by grind
  replace h1 : w.length ≥ 2 := by
    refine (Nat.two_le_iff w.length).mpr ?_
    constructor
    · exact Nat.ne_zero_iff_zero_lt.mpr (List.length_pos_iff.mpr hw)
    exact h1
  by_cases h2 : w.length = 2
  · obtain ⟨g₁, g₂, hweqab⟩  := List.length_eq_two.mp h2
    have hwneNil : w ≠ [] := by
      exact List.ne_nil_of_length_eq_add_one h2
    have habneNil : [g₁, g₂] ≠ [] := List.cons_ne_nil g₁ [g₂]
    have : mu (hd := hd) w hwneNil = tropmul (hd := hd) g₁.val g₂.val := by
      calc
        mu (hd := hd) w hwneNil = mu (hd := hd) [g₁, g₂] habneNil := by congr
        _ = tropmul (hd := hd) g₁.val
            (mu (hd := hd) [g₂] (List.cons_ne_nil g₂ [])) := by
          exact mu_cons g₁ [g₂] (List.cons_ne_nil g₂ [])
        _ = tropmul (hd := hd) g₁.val g₂.val := Matrix.ext_col (congrFun rfl)
    rw [this]
    obtain ⟨x, hx⟩ := tropmul_witness g₁.val g₂.val i j
    obtain ⟨x', hx'⟩ := tropmul_witness g₁.val g₂.val i' j'
    rw [hx, hx']
    calc
      abs (g₁.val i x + g₂.val x j - (g₁.val i' x' + g₂.val x' j'))
        = abs ((g₁.val i x - g₁.val i' x') + (g₂.val x j - g₂.val x' j')) := by
        congr; ring
      _ ≤ abs (g₁.val i x) + abs (g₁.val i' x') + abs (g₂.val x j)
        + abs (g₂.val x' j') := by grind
      _ ≤ 4 * M := by
        have : abs (g₁.val i x) ≤ M := by
          apply hBound
          · exact Finset.coe_mem g₁
        have : abs (g₁.val i' x') ≤ M := by
          apply hBound
          · exact Finset.coe_mem g₁
        have : abs (g₂.val x j) ≤ M := by
          apply hBound
          · exact Finset.coe_mem g₂
        have : abs (g₂.val x' j') ≤ M := by
          apply hBound
          · exact Finset.coe_mem g₂
        grind
  replace h2 : w.length ≥ 3 := by
    grind only
  clear h1
  let l := w.length
  let w₁ := (w.splitAt (l - 1)).1
  let w₂ := (w.splitAt (l - 1)).2
  have : w₂.length = 1 := by
    grind
  obtain ⟨g₂, hg₂⟩ := List.length_eq_one_iff.mp this
  have h1 : w = (w.splitAt (l - 1)).1 ++ (w.splitAt (l - 1)).2 := by
    exact list_decomp_lemma w (l - 1)
  replace hg₂ : w = w₁ ++ [g₂] := by
    grind
  let w_mid := (w₁.splitAt 1).2
  let w₃ := (w₁.splitAt 1).1
  have : w₃.length = 1 := by
    grind
  obtain ⟨g₁, hg₁⟩ := List.length_eq_one_iff.mp this
  have w_decomp : w = [g₁] ++ w_mid ++ [g₂] := by
    grind
  have hw_mid : w_mid ≠ [] := by
    grind
  let A : Matrix (Fin d) (Fin d) ℤ := mu (hd := hd) w_mid hw_mid
  have hw₁ : w₁ ≠ [] := by
    grind
  have h_decomp : mu (hd := hd) w hw = tropmul (hd := hd)
    (tropmul (hd := hd) g₁.val A) g₂.val := by
    calc
      mu (hd := hd) w hw = mu (hd := hd) (w₁ ++ [g₂]) (by grind) := by
        grind only
      _ = tropmul (hd := hd) (mu (hd := hd) w₁ hw₁)
        (mu (hd := hd) [g₂] (List.cons_ne_nil g₂ [])) := by
        apply mu_morphism
      _ = tropmul (hd := hd) (mu (hd := hd) w₁ hw₁)
        g₂.val := Matrix.ext_col (congrFun rfl)
      _ = tropmul (hd := hd) (mu (hd := hd) ([g₁] ++ w_mid) (by grind))
        g₂.val := by
        congr; grind
      _ = tropmul (hd := hd) (tropmul (hd := hd) (mu (hd := hd)
        [g₁] (List.cons_ne_nil g₁ [])) (mu (hd := hd) w_mid hw_mid)) g₂.val := by
        congr
        apply mu_morphism
      _ = tropmul (hd := hd) (tropmul (hd := hd) g₁.val (mu (hd := hd) w_mid hw_mid))
        g₂.val := Matrix.ext_col (congrFun rfl)
      _ = tropmul (hd := hd) (tropmul (hd := hd) g₁.val A) g₂.val := by congr
  have : ∀ i₁ j₁ i₂ j₂ : Fin d, mu (hd := hd) w hw i₁ j₁ ≥ mu (hd := hd) w hw i₂ j₂
    - 4 * M := by
    rw [h_decomp]
    intro i₁ j₁ i₂ j₂
    obtain ⟨y, hy⟩ := tropmul_witness (tropmul (hd := hd) g₁.val A) g₂.val i₂ j₂
    obtain ⟨x, hx⟩ := tropmul_witness g₁.val A i₂ y
    have h₂ : (tropmul (hd := hd) (tropmul (hd := hd) g₁.val A) g₂.val) i₂ j₂
      = (g₁.val i₂ x) + (A x y) + (g₂.val y j₂) := by
      rw [hy, hx]
    calc
      (tropmul (hd := hd) (tropmul (hd := hd) g₁.val A) g₂.val) i₁ j₁
      _  ≥ ((tropmul (hd := hd) g₁.val A) i₁ y) + (g₂.val y j₁) := by
        apply tropmul'_ge
      _ ≥ g₁.val i₁ x + A x y + (g₂.val y j₁) := by
        apply Int.add_le_add
        · apply tropmul'_ge
        · rfl
      _ = (g₁.val i₁ x - g₁.val i₂ x) + g₁.val i₂ x + A x y + (g₂.val y j₁ -
        g₂.val y j₂) + g₂.val y j₂ := by ring
      _ ≥ (-abs (g₁.val i₁ x - g₁.val i₂ x)) + g₁.val i₂ x + A x y + (g₂.val y j₁ -
        g₂.val y j₂) + g₂.val y j₂ := by
        refine Int.add_le_add_three ?_ ?_ ?_
        · refine Int.add_le_add ?_ ?_
          · refine Int.add_le_add ?_ ?_
            · apply neg_abs_le
            rfl
          rfl
        · rfl
        rfl
      _ ≥ (-abs (g₁.val i₁ x - g₁.val i₂ x)) + g₁.val i₂ x + A x y - abs (g₂.val y j₁ -
        g₂.val y j₂) + g₂.val y j₂ := by
        refine Int.add_le_add_three ?_ ?_ ?_
        · refine Int.add_le_add ?_ ?_
          · refine Int.add_le_add ?_ ?_
            · rfl
            rfl
          rfl
        · apply neg_abs_le
        rfl
      _ ≥ - (abs (g₁.val i₁ x) + abs (g₁.val i₂ x)) + g₁.val i₂ x + A x y
        - (abs (g₂.val y j₁) + abs (g₂.val y j₂)) + g₂.val y j₂ := by
        refine Int.add_le_add_three ?_ ?_ ?_
        · refine Int.add_le_add ?_ ?_
          · refine Int.add_le_add ?_ ?_
            · refine Int.neg_le_neg ?_; apply abs_sub
            rfl
          rfl
        · exact Int.neg_le_neg (abs_sub (g₂.val y j₁) (g₂.val y j₂))
        rfl
      _ ≥ - (M + M) + g₁.val i₂ x + A x y
        - (M + M) + g₂.val y j₂ := by
        refine Int.add_le_add_three ?_ ?_ ?_
        · refine Int.add_le_add ?_ ?_
          · refine Int.add_le_add ?_ ?_
            · refine Int.neg_le_neg ?_
              refine Int.add_le_add ?_ ?_ <;> (apply hBound; exact Finset.coe_mem g₁)
            rfl
          rfl
        · refine Int.neg_le_neg ?_
          refine Int.add_le_add ?_ ?_ <;> (apply hBound; exact Finset.coe_mem g₂)
        rfl
      _ = g₁.val i₂ x + A x y + g₂.val y j₂ - 4 * M := by ring
      _ = (tropmul (hd := hd) (tropmul (hd := hd) g₁.val A) g₂.val) i₂ j₂ - 4 * M := by
        rw [← h₂]
  replace : ∀ i₁ j₁ i₂ j₂ : Fin d, mu (hd := hd) w hw i₁ j₁ - mu (hd := hd) w hw i₂ j₂
    ≤ 4 * M := by
    intro _ _ _ _
    apply Int.sub_left_le_of_le_add
    (expose_names; exact Int.le_add_iff_sub_le.mpr (this i₂ j₂ i₁ j₁))
  apply abs_le'.mpr
  constructor
  · apply this
  rw [neg_sub]; apply this

lemma pi_map_bounded {d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
  {M : ℕ} {hBound : IsBoundedBy Gamma M} :
  (w : List {A // A ∈ Gamma}) → (hw : w ≠ []) → ∀ i j : Fin d,
  abs (pi_map (hd := hd) (mu (hd := hd) w hw) i j) ≤ 4 * M := by
  let base : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  intro w hw
  have : ∀ i' j' : Fin d, (mu (hd := hd) w hw) i' j' - (mu (hd := hd) w hw)
      base base
    = pi_map (hd := hd) (mu (hd := hd) w hw) i' j' := by
    rw [pi_map]
    intro i' j'
    grind only
  intro i j
  calc
    abs (pi_map (hd := hd) (mu (hd := hd) w hw) i j)
      = abs ((mu (hd := hd) w hw) i j - (mu (hd := hd) w hw)
      base base) := by rw [this]
    _ ≤ 4 * M := by
      apply bound_on_proj_equiv_classes; exact hBound

def L (d : ℕ) (M : ℕ) : ℕ := (8 * M + 1) ^ (d ^ 2) + 1
/-
This is a parameter that will come up repeatedly. Lemma pi_map_bounded implies that if
we apply pi_map to the product of a list from Gamma, where Gamma is bounded by M, then
the pi_map can only take one of (8 * M + 1) ^ (d ^ 2) values. Consequently, we can
apply the pigeonhole principle to any collection of (8 * M + 1) ^ (d ^ 2) + 1 such
matrices.
-/

lemma pigeonhole_lemma
  {d K : ℕ} (f : Fin ((2 * K + 1) ^ (d ^ 2) + 1) → Matrix (Fin d) (Fin d) ℤ)
  (hf : ∀ n : Fin ((2 * K + 1) ^ (d ^ 2) + 1), ∀ i j : Fin d,
  abs (f n i j) ≤ K)
  : ∃ n₁ n₂ : Fin ((2 * K + 1) ^ (d ^ 2) + 1), n₁ < n₂ ∧ f n₁ = f n₂ := by
  let N : ℕ := (2 * K + 1) ^ (d ^ 2) + 1
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let J := {z : ℤ // z ∈ I}
  let g : Fin N → (Fin d → Fin d → J) := fun n i j =>
    ⟨f n i j,
      Finset.mem_Icc.mpr <| by
        have habs : |f n i j| ≤ K := hf n i j
        rcases abs_le.mp habs with ⟨hlo, hhi⟩
        exact ⟨hlo, hhi⟩⟩
  have hIcard : I.card = 2 * K + 1 := by
    unfold I
    rw [Int.card_Icc]
    simp
    lia
  have hJcard : Fintype.card J = 2 * K + 1 := by
    rw [Fintype.card_coe]
    exact hIcard
  have hgcard : Fintype.card (Fin d → Fin d → J) =
      (2 * K + 1) ^ (d ^ 2) := by
    simp [Fintype.card_pi, hJcard, pow_two]
    ring
  have hcard : Fintype.card (Fin d → Fin d → J) <
      Fintype.card (Fin N) := by
    rw [hgcard, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨n₁, n₂, hne, hg_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hneq : n₁ ≠ n₂ := hne
  by_cases hlt : n₁ < n₂
  · refine ⟨n₁, n₂, hlt, ?_⟩
    ext i j
    exact congrArg Subtype.val
      (congrFun (congrFun hg_eq i) j)
  · have hlt' : n₂ < n₁ := lt_of_le_of_ne (le_of_not_gt hlt) hneq.symm
    refine ⟨n₂, n₁, hlt', ?_⟩
    ext i j
    exact congrArg Subtype.val
      (congrFun (congrFun hg_eq i) j).symm

theorem Gaubert_theorem
/-This result is due to S. Gaubert in "On the Burnside Problem for Semigroups of
Matrices in the $(\max, +)$ Algebra" (Theorem 3.5). Gaubert's result is stated in more
generality, but we prove here the version used by Daviaud et al. for their result.-/
{d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
  {M : ℕ} {hBound : IsBoundedBy Gamma M} (W : Fin (L d M) → List {A // A ∈ Gamma})
  (hW : ∀ n : Fin (L d M), W n ≠ []) :
  ∃ n₁ n₂ : Fin (L d M), ∃ r : ℤ, n₁ < n₂ ∧ proj_equivalence (mu (hd := hd)
  (W n₁) (by grind)) (mu (hd := hd) (W n₂) (by grind)) r:= by
  let ell : ℕ := L d M
  let f : Fin ell → Matrix (Fin d) (Fin d) ℤ :=
    fun n => pi_map (hd := hd) (mu (hd := hd) (W n) (by grind))
  let K := 4 * M
  have hell : ell = (2 * K + 1) ^ (d ^ 2) + 1 := by
    calc
      ell = (8 * M + 1) ^ (d ^ 2) + 1 := rfl
      _ = (2 * (4 * M) + 1) ^ (d ^ 2) + 1 := by ring
      _ = (2 * K + 1) ^ (d ^ 2) + 1 := rfl
  have hell' : Fin (L d M) = Fin ell := by
    congr
  rw [hell] at f
  have h1 : ∀ n : Fin ell, ∀ i j : Fin d, abs (pi_map (hd := hd)
    (mu (hd := hd) (W n) (by grind)) i j) ≤ K := by
    intro n
    apply pi_map_bounded
    exact hBound
  have h2 : ∃ n₁ n₂ : Fin ((2 * K + 1) ^ (d ^ 2) + 1), n₁ < n₂ ∧ pi_map (hd := hd)
    (mu (hd := hd) (W ⟨n₁, by grind⟩) (by grind))
    = pi_map (hd := hd) (mu (hd := hd) (W ⟨n₂, by grind⟩) (by grind)) := by
    apply pigeonhole_lemma
    intro n i j
    have hn : n ≤ ell := by grind
    apply h1
  obtain ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩, ⟨hn₁ltn₂, hn₁n₂⟩⟩ := h2
  let A := (mu (hd := hd) (W ⟨n₁, by grind⟩) (by grind))
  let B := (mu (hd := hd) (W ⟨n₂, by grind⟩) (by grind))
  have h_existsr : ∃ r : ℤ, proj_equivalence (mu (hd := hd)
    (W ⟨n₁, by grind⟩) (by grind)) (mu (hd := hd) (W ⟨n₂, by grind⟩) (by grind)) r := by
    apply (seeing_proj_equivalence_through_pi_map A B).mpr
    apply hn₁n₂
  obtain ⟨r, hr⟩ := h_existsr
  use ⟨n₁, by grind⟩, ⟨n₂, by grind⟩, r
  grind only


lemma take_ne_Nil (alpha : Type*) (w : List alpha) (n : ℕ) (hw : w ≠ []) (hn : n ≠ 0)
  : (w.take n) ≠ [] := by
  replace hn : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn
  induction w, hw using List.recOnNeNil with
  | singleton a =>
  · have : [a].take n = [a] := by
      ext i b
      induction n, hn using Nat.le_induction with
      | base =>
      · grind
      | succ k hk ih =>
      · grind
    grind
  | cons a x hx ih =>
  · have : (a :: x).take n = [a] ++ (x.take (n - 1)) := by
      ext i b
      grind
    grind

def wordsOfLength {α : Type*} (S : Finset α)
[DecidableEq S] :
    ℕ → Finset (List {a // a ∈ S})
  | 0 => {[]}
  | n + 1 => S.attach.biUnion fun a => (wordsOfLength S n).image (a :: ·)

lemma mem_wordsOfLength {α : Type*} (S : Finset α)
[DecidableEq S] {n : ℕ}
    {w : List {a // a ∈ S}} :
    w ∈ wordsOfLength S n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength]
  | succ n ih =>
      cases w with
      | nil => simp [wordsOfLength]
      | cons a tail => simp [wordsOfLength, ih]

lemma wordsOfLength_Ne {α : Type*} (S : Finset α) (hS : S.Nonempty) (n : ℕ) :
  ∃ w : List {a // a ∈ S}, w.length = n := by
  induction n with
  | zero => use []; simp
  | succ _ ih =>
  · obtain ⟨w, hw_⟩ := ih; obtain ⟨a, ha⟩ := hS
    use ⟨a, ha⟩ :: w; simp only [List.length_cons, Nat.add_right_cancel_iff]; exact hw_

@[simp]
def tropnorm
/-This tropnorm is the tropical norm of a matrix, i.e. the sum of its entries.
As we'll show soon, this functional is "tropically
submultipicative" (which is classically subadditive), hence why we call it a
norm.-/
{d : ℕ} {hd : d ≥ 1} (A : Matrix (Fin d) (Fin d) ℤ) : ℤ := by
  let f : Fin d × Fin d → ℤ := fun ij => A ij.1 ij.2
  have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty := by
    refine ⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩,
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩), Finset.mem_univ _⟩
  exact ((Finset.univ : Finset (Fin d × Fin d)).image f).max'
    (Finset.Nonempty.image hne f)

lemma tropnorm_witness
{d : ℕ} {hd : d ≥ 1} (A : Matrix (Fin d) (Fin d) ℤ) :
∃ ij : (Fin d) × (Fin d), A ij.1 ij.2 = tropnorm (hd := hd) A := by
  let f : Fin d × Fin d → ℤ := fun ij => A ij.1 ij.2
  have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty := by
    refine ⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩,
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩), Finset.mem_univ _⟩
  let entries := (Finset.univ : Finset (Fin d × Fin d)).image f
  have hentries : entries.Nonempty := Finset.Nonempty.image hne f
  have hmax : entries.max' hentries ∈ entries := Finset.max'_mem entries hentries
  obtain ⟨ij, _, heq⟩ := Finset.mem_image.mp hmax
  refine ⟨ij, ?_⟩
  simpa [tropnorm, f] using heq

lemma tropnorm_ge
{d : ℕ} {hd : d ≥ 1} (A : Matrix (Fin d) (Fin d) ℤ) : ∀ ij : (Fin d) × (Fin d),
A ij.1 ij.2 ≤ tropnorm (hd := hd) A := by
  intro (i, j)
  let f : Fin d × Fin d → ℤ := fun ij => A ij.1 ij.2
  apply Finset.le_max'
  refine Finset.mem_image.mpr ?_
  use (i, j)
  constructor
  · exact Finset.mem_univ (i, j)
  rfl

lemma tropnorm_subadditive
{d : ℕ} {hd : d ≥ 1} (A B : Matrix (Fin d) (Fin d) ℤ) : tropnorm (hd := hd) (A + B)
≤ tropnorm (hd := hd) A + tropnorm (hd := hd) B := by
  obtain ⟨ij, hij⟩ := tropnorm_witness (hd := hd) (A + B)
  calc
    tropnorm (A + B) = (A + B) ij.1 ij.2 := by grind only
    _ = A ij.1 ij.2 + B ij.1 ij.2 := Matrix.add_apply A B ij.1 ij.2
    _ ≤ tropnorm (hd := hd) A + tropnorm (hd := hd) B := by
      refine Int.add_le_add ?_ ?_ <;> apply tropnorm_ge

def maxtropnorm
/-This returns for a given n ≥ 1 the maximum tropnorm of mu w for all w of length
n. This will be used to define the joint spectral radius. This is the first time
we've had to invoke the assumption that Gamma is nonempty.-/
{d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hGamma : Gamma.Nonempty} (n : ℕ) (hn : n ≥ 1) : ℤ := by
  let ws := wordsOfLength Gamma n
  have hlen : ∀ w ∈ (wordsOfLength Gamma n), w ≠ [] := by
    intro w hw
    apply List.ne_nil_of_length_pos
    rw [mem_wordsOfLength] at hw; exact Nat.lt_of_lt_of_eq hn (id (Eq.symm hw))
  let f : ws → ℤ := fun ⟨w, hw⟩ =>
    tropnorm (hd := hd) (mu (hd := hd) w (hlen w hw))
  have hne : ((wordsOfLength Gamma n).attach.image f).Nonempty := by
    refine Finset.Nonempty.image ?_ f
    refine Finset.attach_nonempty_iff.mpr ?_
    refine Finset.nonempty_def.mpr ?_
    obtain ⟨x, hx⟩ := wordsOfLength_Ne Gamma hGamma n
    use x
    exact (mem_wordsOfLength Gamma).mpr hx
  exact ((wordsOfLength Gamma n).attach.image f).max' hne

lemma maxtropnorm_witness
/-This lemma states that we can find a word w of length n such that mu w has maximal tropnorm, i.e.
such that tropnorm mu w = maxtropnorm n.-/
{d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hGamma : Gamma.Nonempty} (n : ℕ) (hn : n ≥ 1) :
∃ w : List {A // A ∈ Gamma}, ∃ hwlen : w.length = n,
tropnorm (hd := hd) (mu (hd := hd) w
  (by apply List.ne_nil_of_length_pos; rw [hwlen]; omega))
= maxtropnorm (hd := hd) (hGamma := hGamma) n (by omega) := by
  let ws := wordsOfLength Gamma n
  have hws : ws.Nonempty := by
    obtain ⟨w, hwlen⟩ := wordsOfLength_Ne Gamma hGamma n
    exact ⟨w, (mem_wordsOfLength Gamma).2 hwlen⟩
  have hlen : ∀ w ∈ (wordsOfLength Gamma n), w ≠ [] := by
    intro w hw
    apply List.ne_nil_of_length_pos
    rw [mem_wordsOfLength] at hw; exact Nat.lt_of_lt_of_eq hn (id (Eq.symm hw))
  let f : ws → ℤ := fun ⟨w, hw⟩ =>
    tropnorm (hd := hd) (mu (hd := hd) w (hlen w hw))
  have hine : (ws.attach.image f).Nonempty :=
    Finset.Nonempty.image (Finset.attach_nonempty_iff.mpr hws) f
  obtain ⟨wa, hwa, hval⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (ws.attach.image f) hine)
  have hwlen : wa.val.length = n := (mem_wordsOfLength Gamma).mp wa.property
  have hwne : wa.val ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hwlen]
    exact hn
  refine ⟨wa.val, hwlen, ?_⟩
  change tropnorm (hd := hd) (mu (hd := hd) wa.val hwne) =
    maxtropnorm (hd := hd) (hGamma := hGamma) n (by omega)
  dsimp [maxtropnorm, ws]
  exact hval

lemma le_maxtropnorm
{d : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hGamma : Gamma.Nonempty} (n : ℕ) (hn : n ≥ 1) (w : List {A // A ∈ Gamma}) (hwlen : w.length = n) :
tropnorm (hd := hd) (mu (hd := hd) w (by grind))
≤ maxtropnorm (hd := hd) (hGamma := hGamma) n hn := by
  let ws := wordsOfLength Gamma n
  have hlen : ∀ w ∈ (wordsOfLength Gamma n), w ≠ [] := by
    intro w hw
    apply List.ne_nil_of_length_pos
    rw [mem_wordsOfLength] at hw; exact Nat.lt_of_lt_of_eq hn (id (Eq.symm hw))
  let f : ws → ℤ := fun ⟨w, hw⟩ =>
    tropnorm (hd := hd) (mu (hd := hd) w (hlen w hw))
  have hne : ((wordsOfLength Gamma n).attach.image f).Nonempty := by
    refine Finset.Nonempty.image ?_ f
    refine Finset.attach_nonempty_iff.mpr ?_
    refine Finset.nonempty_def.mpr ?_
    obtain ⟨x, hx⟩ := wordsOfLength_Ne Gamma hGamma n
    use x
    exact (mem_wordsOfLength Gamma).mpr hx
  change tropnorm (hd := hd) (mu (hd := hd) w (by grind)) ≤
    ((wordsOfLength Gamma n).attach.image f).max' hne
  apply Finset.le_max'
  refine Finset.mem_image.mpr ?_
  use ⟨w, (mem_wordsOfLength Gamma).mpr hwlen⟩
  constructor
  · exact Finset.mem_attach (wordsOfLength Gamma n) ⟨w, (mem_wordsOfLength Gamma).mpr hwlen⟩
  exact
    tropnorm.congr_simp (mu w (hlen w ((mem_wordsOfLength Gamma).mpr hwlen)))
      (mu w (hlen w ((mem_wordsOfLength Gamma).mpr hwlen))) rfl

/-Our goal is to show that maxtropnorm grows approximately like an affine
function in n, where the slope of the affine function is rational, and moreover
we can compute this slope. The next few lemmas will help us make this slope
explicit.-/

lemma word_take_ne_Nil
{d M : ℕ} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
(w : List {A // A ∈ Gamma})
(hwlen : w.length = L d M + 1) (n : ℕ) (hn : n ≠ 0) : w.take n ≠ [] := by
  refine take_ne_Nil (↥Gamma) w n ?_ hn; grind only [= List.length_nil]

lemma estimate_on_magnitude_of_word_by_length
{d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hBound : IsBoundedBy Gamma M} (w : List {A // A ∈ Gamma}) (hw : w ≠ []) :
∀ i j : Fin d, abs ((mu (hd := hd) w hw) i j) ≤ M * w.length := by
  induction w, hw using List.recOnNeNil with
  | singleton a =>
  · have : [a] ≠ [] := by
      exact List.cons_ne_nil a []
    intro i j
    calc
      abs (mu [a] (List.cons_ne_nil a []) i j) = abs (a.val i j) := by
        exact abs_eq_iff_mul_self_eq.mpr rfl
      _ ≤ M := by
        simp only [IsBoundedBy, Subtype.forall] at hBound; apply hBound; exact Finset.coe_mem a
      _ = M * ([a].length) := by grind
  | cons a x hx ih =>
  · let X := mu (hd := hd) x hx
    let A := mu (hd := hd) [a] (by grind)
    have : mu (hd := hd) ([a] ++ x) (by grind) = tropmul (hd := hd) A X := by
      rw [mu_morphism [a] x]
    intro i j
    replace : ∃ k : Fin d, mu (hd := hd) ([a] ++ x) (by grind) i j =
      A i k + X k j := by rw [this]; apply tropmul_witness A X
    obtain ⟨k, hk⟩ := this
    calc
      abs (mu (hd := hd) (a :: x) (by grind) i j) = abs (mu (hd := hd)
        ([a] ++ x) (by grind) i j) := rfl
      _ = abs (A i k + X k j) := by
        congr
      _ ≤ abs (A i k) + abs (X k j) := abs_add_le (A i k) (X k j)
      _ ≤ M + abs (X k j) := Int.add_le_add_right (hBound a i k) |X k j|
      _ = M + abs (mu (hd := hd) x hx k j) := by congr
      _ ≤ M + (M * x.length) := Int.add_le_add_left (ih k j) ↑M
      _ = M * (1 + x.length) := by ring
      _ = M * ((a :: x).length) := by congr; grind

lemma word_reduction
/-This lemma will be crucial in proving certain estimates on the sequence
maxtropnorm. It says that if we take a word w of length L d M + 1, and we look at
mu (w.take n) for n = 1, …, L d M + 1, we can find n₁, n₂, n₁ < n₂, and r such
that mu (w.take n₂) = tropsmul r (mu (w.take n₁)). It also tells us that when
this happens, we will have a bound on abs (r) that comports with a parameter we
used when defining recurrence_data.-/
{d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hBound : IsBoundedBy Gamma M} (w : List {A // A ∈ Gamma})
(hwlen : w.length = L d M + 1) :
  ∃ n₁ n₂ : Fin (L d M + 1), ∃ r : ℤ,
    ∃ hn₁ne0 : n₁ ≠ 0, ∃ hn₂ne0 : n₂ ≠ 0,
      n₁ < n₂ ∧ proj_equivalence
        (mu (hd := hd) (w.take n₁) (word_take_ne_Nil w hwlen n₁ (by grind)))
        (mu (hd := hd) (w.take n₂) (word_take_ne_Nil w hwlen n₂ (by grind)))
        r
    ∧ abs (r) ≤ M * (L d M + 4) := by
  let f : Fin (L d M) → Matrix (Fin d) (Fin d) ℤ :=
    fun k => mu (hd := hd) (w.take (k + 1))
          (word_take_ne_Nil w hwlen (k + 1)
            (by grind))
  have : ∃ k₁ k₂ : Fin (L d M), ∃ r : ℤ, k₁ < k₂ ∧ proj_equivalence (f k₁)
      (f k₂) r := by
    apply Gaubert_theorem
    · exact hBound
    intro k
    apply word_take_ne_Nil w hwlen
    · omega
  obtain ⟨k₁, k₂, r, ⟨hk₁ltk₂, hk₁k₂r⟩⟩ := this
  let n₁' := k₁.val + 1
  let n₂' := k₂.val + 1
  have hn₁' : n₁' < L d M + 1 := by grind only
  have hn₂' : n₂' < L d M + 1 := by grind only
  let n₁ : Fin (L d M + 1) := ⟨n₁', hn₁'⟩
  let n₂ : Fin (L d M + 1) := ⟨n₂', hn₂'⟩
  have hn₁ne0 : n₁ ≠ 0 := Ne.symm (ne_of_beq_false rfl)
  have hn₂ne0 : n₂ ≠ 0 := Ne.symm (ne_of_beq_false rfl)
  have hn₁ltn₂ : n₁ < n₂ := by grind only
  use n₁, n₂, r, hn₁ne0, hn₂ne0
  constructor
  · exact hn₁ltn₂
  constructor
  · grind only
  let base : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
  have : ∀ i j : Fin d, f k₂ i j = r + f k₁ i j := by
    intro i j
    rw [← tropsmul]
    exact Int.add_left_cancel (congrArg (HAdd.hAdd r)
      (congrFun (congrFun hk₁k₂r i) j))
  replace : ∀ i j : Fin d, r = f k₂ i j - f k₁ i j := by
    intro i j
    rw [tsub_eq_of_eq_add (this i j)]
  let A : Matrix (Fin d) (Fin d) ℤ := f k₁
  let B : Matrix (Fin d) (Fin d) ℤ := f k₂
  let x := ((w.take n₂).splitAt n₁).2
  have hdecomp : ((w.take n₂).splitAt n₁).1 = w.take n₁ := by
    grind only [= List.splitAt_eq, = List.take_take, = min_def]
  replace hdecomp : w.take n₂ = w.take n₁ ++ x := by
    rw [← hdecomp]
    apply list_decomp_lemma
  have h1 : n₁ + x.length = n₂ := by
    calc
      n₁ + x.length = (w.take n₁).length + x.length := by
        rw [@Nat.add_right_cancel_iff]
        refine Eq.symm (List.length_take_of_le ?_)
        omega
      _ = ((w.take n₁) ++ x).length := Eq.symm List.length_append
      _ = (w.take n₂).length := by
        congr
        exact Eq.symm (List.append_cancel_left (congrArg (HAppend.hAppend w) hdecomp))
      _ = n₂ := by refine List.length_take_of_le ?_; grind only
  replace h1 : x.length = n₂ - n₁ := by omega
  have hxneNil : x ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    grind only
  let C : Matrix (Fin d) (Fin d) ℤ := mu (hd := hd) x hxneNil
  replace hdecomp : B = tropmul (hd := hd) A C := by
    calc
      B = mu (hd := hd) (w.take n₂)
          (word_take_ne_Nil w hwlen n₂
            (by grind)) := rfl
      _ = mu (hd := hd) ((w.take n₁) ++ x)
        (List.append_ne_nil_of_right_ne_nil (List.take (↑n₁) w) hxneNil) := by
        congr
      _ = tropmul (mu (hd := hd) (w.take n₁) (by grind))
        (mu (hd := hd) x hxneNil) := by
        apply mu_morphism
      _ = tropmul A C := rfl
  have h2 : ∃ k : Fin d, (tropmul (hd := hd) A C) base base = A base k
    + C k base := by
    apply tropmul_witness
  obtain ⟨k, hk⟩ := h2
  calc
    abs (r) = abs (B base base - A base base) := by congr; apply this
    _ = abs ((tropmul (hd := hd) A C) base base - A base base) := by
      congr; rw [hdecomp]
    _ = abs (A base k + C k base - A base base) := by
      exact (sq_eq_sq_iff_abs_eq_abs (tropmul A C base base - A base base)
            (A base k + C k base - A base base)).mp
        (congrFun (congrArg HPow.hPow (congrFun (congrArg HSub.hSub hk)
        (A base base))) 2)
    _ = abs ((A base k - A base base) + C k base) := by
      congr; rw [@add_sub_right_comm]
    _ ≤ abs (A base k - A base base) + abs (C k base) := by
      exact abs_add_le (A base k - A base base) (C k base)
    _ ≤ 4 * M + abs (C k base) := by
      refine Int.add_le_add_right ?_ |C k base|
      apply bound_on_proj_equiv_classes; exact hBound
    _ ≤ 4 * M + (M * (x.length)) := by
      refine Int.add_le_add_left ?_ (4 * ↑M)
      apply estimate_on_magnitude_of_word_by_length; exact hBound
    _ = 4 * M + (M * (n₂ - n₁)) := by congr; grind only
    _ ≤ 4 * M + (M * (L d M)) := by
      refine Int.add_le_add_left ?_ (4 * ↑M)
      refine Int.mul_le_mul ?_ ?_ ?_ ?_
      · rfl
      · omega
      · grind only
      · omega
    _ = M * (L d M + 4) := by ring

@[simp]
def isAnIncrementTuple
    {d M : ℕ} {hd : d ≥ 1}
    {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
    (w : List {A // A ∈ Gamma})
    (hwlen : w.length = L d M + 1)
    (n₁ n₂ : Fin (L d M + 1))
    (hn₁ne0 : n₁ ≠ 0)
    (hn₂ne0 : n₂ ≠ 0)
    (_hn₁ltn₂ : n₁ < n₂)
    (r : ℤ) : Bool :=
  let left  := mu (hd := hd) (w.take n₁)
    (take_ne_Nil _ w n₁ (List.ne_nil_of_length_eq_add_one hwlen)
      (by grind))
  let right := mu (hd := hd) (w.take n₂)
    (take_ne_Nil _ w n₂ (List.ne_nil_of_length_eq_add_one hwlen)
      (by grind))
  decide (proj_equivalence left right r)

@[simp]
def recurrence_data
/-The significance of this quantity comes from word_reduction.-/
{d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} :
Finset ({w : List {A // A ∈ Gamma} // w ∈ wordsOfLength Gamma (L d M + 1)} ×
(Fin (L d M + 1)) × (Fin (L d M + 1)) × ℤ) :=
  let ws := wordsOfLength Gamma (L d M + 1)
  let indices := (Finset.univ : Finset (Fin (L d M + 1)))
  let increments : Finset ℤ :=
    Finset.Icc (- M * (L d M + 4) : ℤ) (M * (L d M + 4) : ℤ)
    /-The quantity M * (L d M + 4) comes from word_reduction. We need a bound
    here to ensure that we get a finite set when this is all done.-/
  let candidates := ws.attach.product (indices.product (indices.product increments))
  let valid := candidates.filter fun x =>
    let w : List {A // A ∈ Gamma} := x.1.val
    let hwlen := (mem_wordsOfLength Gamma).mp x.1.property
    let n₁ : Fin (L d M + 1) := x.2.1
    let n₂ : Fin (L d M + 1) := x.2.2.1
    let r : ℤ := x.2.2.2
    if h : n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₁ < n₂ then
      isAnIncrementTuple (hd := hd) w hwlen n₁ n₂ h.1 h.2.1 h.2.2 r = true
    else False
  valid

def increments {d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} :
Finset ℚ :=
  let valid := recurrence_data (d := d) (M := M) (hd := hd) (Gamma := Gamma)
  let f : valid → ℚ := fun x =>
    let n₁ : Fin (L d M + 1) := x.val.2.1
    let n₂ : Fin (L d M + 1) := x.val.2.2.1
    let r : ℤ := x.val.2.2.2
    let n₁' : ℤ := n₁
    let n₂' : ℤ := n₂
    r / (n₂' - n₁')
  valid.attach.image f

lemma recurrence_data_nE {d M : ℕ} {hd : d ≥ 1}
{Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} {hBound : IsBoundedBy Gamma M}
{hGamma : Gamma.Nonempty} :
(recurrence_data (hd := hd) (Gamma := Gamma) (M := M)).Nonempty := by
  apply Finset.nonempty_def.mpr
  have : ∃ w : List {A // A ∈ Gamma}, w.length = L d M + 1 := by
    apply wordsOfLength_Ne (hS := hGamma)
  obtain ⟨w, hwlen⟩ := this
  have : ∃ n₁ n₂ : Fin (L d M + 1), ∃ r : ℤ,
    ∃ hn₁ne0 : n₁ ≠ 0, ∃ hn₂ne0 : n₂ ≠ 0,
      n₁ < n₂ ∧ proj_equivalence
        (mu (hd := hd) (w.take n₁) (word_take_ne_Nil w hwlen n₁ (by grind)))
        (mu (hd := hd) (w.take n₂) (word_take_ne_Nil w hwlen n₂ (by grind)))
        r
    ∧ abs (r) ≤ M * (L d M + 4) := by
    apply word_reduction
    · exact hBound
    exact hwlen
  obtain ⟨n₁, n₂, r, hn₁ne0, hn₂ne0, hn₁ltn₂, hproj, hr⟩ := this
  use (⟨w, (mem_wordsOfLength Gamma).mpr hwlen⟩, n₁, n₂, r)
  simp only [recurrence_data, neg_mul, Finset.product_eq_sprod, ne_eq, isAnIncrementTuple,
    proj_equivalence, mu, List.recOnNeNil, tropmul, dite_false_right, Finset.mem_filter,
    Finset.mem_product, Finset.mem_attach, Finset.mem_univ, Finset.mem_Icc, true_and]
  constructor
  · exact abs_le.mp hr
  constructor
  · simpa [isAnIncrementTuple, proj_equivalence] using decide_eq_true hproj
  · exact ⟨hn₁ne0, hn₂ne0, hn₁ltn₂⟩

lemma increments_nE {d M : ℕ} {hd : d ≥ 1}
{Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} {hBound : IsBoundedBy Gamma M}
{hGamma : Gamma.Nonempty} :
(increments (hd := hd) (Gamma := Gamma) (M := M)).Nonempty := by
  unfold increments
  dsimp only
  apply Finset.Nonempty.image
  obtain ⟨x, hx⟩ := recurrence_data_nE (hd := hd) (hGamma := hGamma)
    (hBound := hBound)
  exact ⟨⟨x, hx⟩, Finset.mem_attach _ _⟩

def max_increment {d M : ℕ} {hd : d ≥ 1}
{Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)} {hBound : IsBoundedBy Gamma M}
{hGamma : Gamma.Nonempty} : ℚ :=
  (increments (hd := hd) (Gamma := Gamma) (M := M)).max'
  (by apply increments_nE <;> trivial)

lemma DGM_upper_bound
{d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hBound : IsBoundedBy Gamma M} {hGamma : Gamma.Nonempty} :
∃ b : ℚ, ∀ n : ℕ, (hn : n ≥ 1)
→ maxtropnorm (hd := hd) (hGamma := hGamma) n hn
≤ max_increment (hd := hd) (hBound := hBound) (hGamma := hGamma) * n + b := by
  let s : (n : ℕ) → (hn : n ≥ 1) → ℚ :=
    fun n hn => maxtropnorm (hd := hd) (hGamma := hGamma) n hn
  let q : ℚ := max_increment (hd := hd) (hBound := hBound) (hGamma := hGamma)
  let f : Fin (L d M + 2) → ℚ := fun k => s (k + 1) (Nat.le_add_left 1 ↑k) - q * (k + 1)
  have h0 : ∀ k : Fin (L d M + 2),
      s ((k : ℕ) + 1) (by omega) =
        q * ((((k : ℕ) + 1 : ℕ) : ℚ)) + f k := by
    intro k; dsimp [f]; push_cast; ring
  let u : Finset (Fin (L d M + 2)) := Finset.univ
  have huNe : u.Nonempty := by
    refine Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp ?_)
    exact Nat.zero_lt_succ ((8 * M + 1) ^ d ^ 2 + 2)
  have huimNe : (u.image f).Nonempty := Finset.Nonempty.image huNe f
  let b : ℚ := (u.image f).max' huimNe
  have hfkleb : ∀ k : Fin (L d M + 2), f k ≤ b := by
    intro k
    apply Finset.le_max'
    refine Finset.mem_image.mpr ?_; use k; grind only [← Finset.mem_univ]
  use b
  have h_strong_inductive_claim : ∀ u : ℕ, 1 ≤ u → ∀ t : ℕ, (h1let : 1 ≤ t) → (htleu : t ≤ u) →
  maxtropnorm (hd := hd) (Gamma := Gamma) (hGamma := hGamma) t h1let ≤ q * t + b := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
    · intro t h1let htle1
      replace htle1 : t = 1 := by omega
      calc
        maxtropnorm (hd := hd) (hGamma := hGamma) t h1let =
          s 1 NeZero.one_le := by grind only
        _ = (q * 1) + (f ⟨0, Nat.zero_lt_succ ((8 * M + 1) ^ d ^ 2 + 2)⟩) := by ring
        _ ≤ (q * 1) + b := Rat.add_le_add_left.mpr (hfkleb ⟨0, Nat.zero_lt_succ
          ((8 * M + 1) ^ d ^ 2 + 2)⟩)
        _ = (q * t) + b := by rw [htle1]; exact (add_left_inj b).mpr rfl
    | succ m hm ih =>
    · by_cases h_cases : m ≤ L d M + 1
      · intro t h1let htlem1
        have : t - 1 < L d M + 2 := by omega
        let t' : Fin (L d M + 2) := ⟨t - 1, this⟩
        calc
          maxtropnorm (hd := hd) (hGamma := hGamma) t h1let = s t h1let := rfl
          _ = s ((t - 1) + 1) (by omega) := by congr; omega
          _ = (q * ((t - 1) + 1)) + f ⟨t - 1, this⟩ := by
            rw [h0 t']; congr; push_cast; exact (add_left_inj 1).mpr (Nat.cast_pred h1let)
          _ = q * t + f ⟨t - 1, this⟩ := by ring
          _ ≤ q * t + b := Rat.add_le_add_left.mpr (hfkleb ⟨t - 1, by omega⟩)
      intro t h1let htlem1
      by_cases htlem : t ≤ m
      · apply ih; exact htlem
      replace htlem : t = m + 1 := by omega
      replace h_cases : m ≥ L d M + 2 := by omega
      obtain ⟨w, hw0⟩ := maxtropnorm_witness (d := d) (hd := hd) (Gamma := Gamma) (hGamma := hGamma)
        (n := t) (hn := h1let)
      obtain ⟨hwlen, hwnorm⟩ := hw0
      have hw : w ≠ [] := by
        exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_eq h1let (id (Eq.symm hwlen)))
      let w₀ : List {A // A ∈ Gamma} := (w.splitAt (L d M + 1)).1
      have hw₀len : w₀.length = L d M + 1 := by grind only [= List.splitAt_eq,
        = List.length_take, = min_def]
      have hw₀ : w₀ ≠ [] := List.ne_nil_of_length_eq_add_one hw₀len
      obtain ⟨n₁, n₂, r, hn₁ne0, hn₂ne0, ⟨hn₁ltn₂, ⟨hproj, hrbound⟩⟩⟩ :=
      word_reduction (hd := hd) (hBound := hBound) w₀ hw₀len
      let q' : ℚ := r / ((n₂ : ℤ) - (n₁ : ℤ))
      have hq'leq : q' ≤ q := by
        have hq : q = (increments (hd := hd) (Gamma := Gamma) (M := M)).max'
          (by apply increments_nE <;> trivial) := Rat.ext rfl rfl
        rw [hq]
        apply Finset.le_max'
        rw [increments]
        apply Finset.mem_image.mpr
        let wa : {w : List {A // A ∈ Gamma} //
            w ∈ wordsOfLength Gamma (L d M + 1)} :=
          ⟨w₀, (mem_wordsOfLength Gamma).mpr hw₀len⟩
        let rawCandidate :=
          (wa, n₁, n₂, r)
        have hcandidate_mem : rawCandidate ∈
            recurrence_data (hd := hd) (Gamma := Gamma) (M := M) := by
          simp only [recurrence_data, neg_mul, Finset.product_eq_sprod, ne_eq, isAnIncrementTuple,
            proj_equivalence, mu, List.recOnNeNil, tropmul, dite_false_right, Finset.mem_filter,
            Finset.mem_product, Finset.mem_attach, Finset.mem_univ, Finset.mem_Icc, true_and]
          constructor
          · exact abs_le.mp hrbound
          · refine ⟨⟨hn₁ne0, hn₂ne0, hn₁ltn₂⟩, ?_⟩
            simpa [isAnIncrementTuple, proj_equivalence] using
              decide_eq_true hproj
        let candidateSubtype : recurrence_data (hd := hd) (Gamma := Gamma) (M := M) :=
          ⟨rawCandidate, hcandidate_mem⟩
        use candidateSubtype
        constructor
        · exact Finset.mem_attach _ candidateSubtype
        · rfl
      let x₁ := w.take n₁
      let x₂ := w.take n₂
      have hx₁ : x₁ = w₀.take n₁ := by grind only [= List.splitAt_eq, = List.take_take,
        = min_def]
      have hx₂ : x₂ = w₀.take n₂ := by grind only [= List.splitAt_eq, = List.take_take,
        = min_def]
      let y := (w.splitAt n₂).2
      have hx₂yeqw : x₂ ++ y = w := by
        calc
          x₂ ++ y = (w.take n₂) ++ (w.splitAt n₂).2 := rfl
          _ = (w.splitAt n₂).1 ++ (w.splitAt n₂).2 := by
            congr; grind only [= List.splitAt_eq]
          _ = w := Eq.symm (list_decomp_lemma w ↑n₂)
      let A₁ : Matrix (Fin d) (Fin d) ℤ := mu (hd := hd) (x₁) (by grind)
      let A₂ : Matrix (Fin d) (Fin d) ℤ := mu (hd := hd) (x₂) (by grind)
      have hA₁A₂ : A₂ = tropsmul r A₁ := by
        calc
          A₂ = mu (hd := hd) (x₂) (by grind) := rfl
          _ = mu (hd := hd) (w₀.take n₂) (by grind) := by congr
          _ = tropsmul r (mu (hd := hd) (w₀.take n₁) (by grind)) := by
            exact Matrix.ext_col (congrFun (congrArg Matrix.col hproj))
          _ = tropsmul r (mu (hd := hd) (x₁) (by grind)) := by grind only
          _ = tropsmul r A₁ := rfl
      replace hA₁A₂ : ∀ i' j' : Fin d, A₂ i' j' = r + A₁ i' j' := by
        intro i' j'
        exact Int.add_left_cancel (congrArg (HAdd.hAdd r) (congrFun (congrFun hA₁A₂ i') j'))
      let B : Matrix (Fin d) (Fin d) ℤ := mu (hd := hd) y (by grind)
      have hwsplit : w = x₂ ++ y := by grind only
      replace hwsplit : mu (hd := hd) w (by grind) = tropmul (hd := hd) A₂ B := by
        calc
          mu (hd := hd) w (by grind) = mu (hd := hd) (x₂ ++ y) (by grind) := by congr
          _ = tropmul (hd := hd) (mu (hd := hd) x₂ (by grind)) (mu (hd := hd) y (by grind)) := by
            apply mu_morphism
          _ = tropmul (hd := hd) A₂ B := by congr
      obtain ⟨ij, hij⟩ := tropnorm_witness (mu (hd := hd) w (by grind))
      let i : Fin d := ij.1
      let j : Fin d := ij.2
      obtain ⟨k, hk⟩ := tropmul_witness (hd := hd) A₂ B i j
      let z : List {A // A ∈ Gamma} := x₁ ++ y
      let zlen : ℕ := z.length
      have h1lezlen : zlen ≥ 1 := by grind only [= List.splitAt_eq, = List.length_append,
        = List.length_drop]
      have hzlenlwm : zlen ≤ m := by grind =>
        instantiate only [= List.splitAt_eq, = List.take_append_of_le_length, = List.length_append]
        instantiate only [= List.length_take, = List.length_drop]
        instantiate only [= min_def]
      have hz : z ≠ [] := by
        exact List.ne_nil_of_length_pos h1lezlen
      calc
        (maxtropnorm (hd := hd) (Gamma := Gamma) (hGamma := hGamma) t h1let : ℚ) =
          tropnorm (hd := hd) (mu (hd := hd) w hw) := by
          exact Rat.intCast_inj.mpr (id (Eq.symm hwnorm))
        _ = (mu (hd := hd) w hw) i j := by
          exact Rat.intCast_inj.mpr (id (Eq.symm hij))
        _ = (tropmul (hd := hd) A₂ B) i j := by
          exact Rat.intCast_inj.mpr (congrFun (congrFun hwsplit i) j)
        _ = A₂ i k + B k j := by
          rw [hk]; exact Rat.intCast_add (A₂ i k) (B k j)
        _ = r + (A₁ i k + B k j) := by
          rw [← add_assoc]
          exact add_right_cancel_iff.mpr (by exact_mod_cast (hA₁A₂ i k))
        _ ≤ r + (tropmul (hd := hd) A₁ B) i j := by
          exact Rat.add_le_add_left.mpr (by exact_mod_cast (tropmul'_ge A₁ B i j k))
        _ ≤ r + tropnorm (hd := hd) (tropmul (hd := hd) A₁ B) := by
          exact Rat.add_le_add_left.mpr (by exact_mod_cast (tropnorm_ge (tropmul (hd := hd) A₁ B)
            (i, j)))
        _ = r + tropnorm (hd := hd) (mu (hd := hd) (x₁ ++ y) (by grind only)) := by
          congr; rw [← mu_morphism]
        _ = r + tropnorm (hd := hd) (mu (hd := hd) (z) hz) := rfl
        _ ≤ r + maxtropnorm (hd := hd) (hGamma := hGamma) zlen (by grind only) := by
          exact Rat.add_le_add_left.mpr (by exact_mod_cast (le_maxtropnorm (hd := hd)
            (hGamma := hGamma) (n := zlen) (hn := h1lezlen) (w := z) (by grind only)))
        _ ≤ r + (q * zlen + b) := by
          refine Rat.add_le_add_left.mpr ?_
          apply ih; trivial
        _ = (q' * (n₂ - n₁)) + (q * zlen + b) := by
          congr 1
          dsimp [q']
          have hint : ((n₂ - n₁ : ℕ) : ℚ) = ((n₂ : ℤ) - (n₁ : ℤ) : ℚ) := by
            exact_mod_cast (Int.ofNat_sub (Nat.le_of_lt hn₁ltn₂))
          have hnat : ((n₂ - n₁ : ℕ) : ℚ) = (n₂ : ℚ) - (n₁ : ℚ) := by
            exact_mod_cast (Nat.cast_sub (Nat.le_of_lt hn₁ltn₂))
          rw [← hint, ← hnat]
          have hd0 : ((n₂ - n₁ : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hn₁ltn₂)
          exact (div_mul_cancel₀ (r : ℚ) hd0).symm
        _ ≤ q * (n₂ - n₁) + (q * zlen + b) := by
          have hd : 0 ≤ ((n₂ : ℚ) - (n₁ : ℚ)) :=
            sub_nonneg.mpr (by exact_mod_cast hn₁ltn₂.le)
          have hm : q' * ((n₂ : ℚ) - (n₁ : ℚ)) ≤
              q * ((n₂ : ℚ) - (n₁ : ℚ)) := by
            have hdiff : 0 ≤ q - q' := sub_nonneg.mpr hq'leq
            have hprod : 0 ≤ (q - q') * ((n₂ : ℚ) - (n₁ : ℚ)) := mul_nonneg hdiff hd
            rw [sub_mul] at hprod; exact sub_nonneg.mp hprod
          convert add_le_add_left hm (q * zlen + b) using 1
        _ = q * (n₂ - n₁ + zlen) + b := by ring
        _ = q * t + b := by
          have hdiff : zlen + (n₂ - n₁) = t := by
            have hx1len : x₁.length = n₁ := by
              dsimp [x₁]; rw [List.length_take, hwlen]; omega
            have hylen : y.length = t - n₂ := by
              dsimp [y]; rw [List.splitAt_eq, List.length_drop, hwlen]
            dsimp [zlen, z]
            rw [List.length_append, hx1len, hylen]; omega
          have hnat : ((n₂ - n₁ : ℕ) : ℚ) = (n₂ : ℚ) - (n₁ : ℚ) := by
            exact_mod_cast (Nat.cast_sub (Nat.le_of_lt hn₁ltn₂))
          rw [← hnat, ← hdiff]; congr; grind only
  intro n hn
  apply h_strong_inductive_claim
  · exact Nat.one_le_of_lt hn
  rfl

lemma DGM_lower_bound
{d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
{hBound : IsBoundedBy Gamma M} {hGamma : Gamma.Nonempty} :
∃ a : ℚ, ∀ n : ℕ, (hn : n ≥ 1)
→ maxtropnorm (hd := hd) (hGamma := hGamma) n hn
≥ max_increment (hd := hd) (hBound := hBound) (hGamma := hGamma) * n + a := by
  sorry

theorem Daviaud_Guillon_Merlet_theorem
    {d M : ℕ} {hd : d ≥ 1} {Gamma : Finset (Matrix (Fin d) (Fin d) ℤ)}
    {hBound : IsBoundedBy Gamma M} {hGamma : Gamma.Nonempty} :
    ∃ q a b : ℚ, ∀ n : ℕ, (hn : n ≥ 1) → ( q * n + a
    ≤ maxtropnorm (hd := hd) (hGamma := hGamma) n hn ∧
    maxtropnorm (hd := hd) (hGamma := hGamma) n hn ≤ q * n + b) := by
  let q : ℚ := max_increment (hd := hd) (hBound := hBound) (hGamma := hGamma)
  obtain ⟨a, ha⟩ := DGM_lower_bound (hd := hd)
  obtain ⟨b, hb⟩ := DGM_upper_bound
  use q, a, b
  intro n hn
  constructor
  · apply ha
  apply hb
