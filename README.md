# tropical_joint_spectral_radius

## GitHub configuration


Our goal for this project is to prove a result of Daviaud-Guillon-Merlet found in
"Comparison of max-plus automata and joint spectral radius of tropical matrices,"
specifically Theorem 6. The result shows that given a fintie family Gamma of
integer-valued matrices, the "joint spectral radius" (to be defined) is rational. This
argument relies on a result of S. Gaubert showing that under these conditions, the
elements of Gamma can occupy at most finitely many tropical projective equivlance
classes.


While the project is ostensibly about tropical linear algebra, we do not use the
tropical algebra package that MathLib provides. An earlier version of this project
used MathLib's tropical algebra package, but this led to some issues. Our goal for this
project is to prove results that are ultimately stated in terms of ℚ, so employing the
tropical algebra package necesssitated translating several results from
ℚ to WithBot ℚ to MaxTropical (WithBot ℚ) and back. This made the proofs and
statements both substantially more tedious, and we hit several roadblocks that
arose entirely from long and involved untanglings of type coercions, where
expressions might be "obviously equal," but demonstrating their equality would
require negotiating how certain numbers had been casted from Fin k to ℕ to ℤ to
ℚ and subtracted and added in different orders. Our hope is that by not passing
in and out of the tropical algebra package, we avoid these labyrinthine sequences
of type conversions.

The cost we pay for this is having to "reinvent the wheel" at times, establishing facts
about, for instance, the operation tropmul -which is just the tropical multiplication
of matrices- which we would never need to establish if we just used the tropical
multiplication provided by the appropriate MathLib package. Another cost we pay is that
by not introducing infinity, we no longer have a tropical 0 for our operations. This
means that we sometimes have to maneuver awkwardly around this 0-shaped hole in what
should be a semiring. For example, the map mu, which takes a list of matrices in
$ℤ^{d × d}$ and outputs their product, can only take as inputs nonempty lists, since we
have no tropical identity matrix. It's possible that another approach to this project
would find some virtuous mean between the frequent type conversions necessitated by
employing the MathLib tropical algebra package and our stubborn insistence on never
introducing infinity to our rings. Nonetheless, this is the approach we employ here.

The "big theorem" is at the end of this document.

Disclaimer: This project used Copilot and certain key points.
