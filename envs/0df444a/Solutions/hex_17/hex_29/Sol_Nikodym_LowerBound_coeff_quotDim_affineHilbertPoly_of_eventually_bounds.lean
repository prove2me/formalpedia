-- Prove2me | solution 1 for Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:35:09.738358+00:00
-- url     : https://prove2.me/submissions/ac8358e8-40e8-4aa8-be79-abebd15b5763

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_18.hex_23.Thm_Nikodym_LowerBound_natDegree_le_and_coeff_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).coeff (quotDim I) = (Δ : ℚ) / (quotDim I).factorial :=
  (natDegree_le_and_coeff_of_eventually_bounds hlow hup).2
end Nikodym.LowerBound
