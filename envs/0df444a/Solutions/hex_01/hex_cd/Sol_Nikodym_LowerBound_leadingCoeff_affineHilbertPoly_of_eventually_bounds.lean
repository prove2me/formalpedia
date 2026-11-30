-- Prove2me | solution 1 for Nikodym.LowerBound.leadingCoeff_affineHilbertPoly_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:52:32.664962+00:00
-- url     : https://prove2.me/submissions/7f36a699-2220-42e0-bc73-783dbe4e3e81

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_17.hex_29.Thm_Nikodym_LowerBound_coeff_quotDim_affineHilbertPoly_of_eventually_bounds
import Theorems.hex_f5.hex_9d.Thm_Nikodym_LowerBound_natDegree_affineHilbertPoly_of_eventually_bounds
import Theorems.hex_7c.hex_8f.Thm_Nikodym_LowerBound_degree_eq_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hΔ : 0 < Δ)
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    (affineHilbertPoly I).leadingCoeff = (degree I : ℚ) / (quotDim I).factorial := by
  rw [leadingCoeff, natDegree_affineHilbertPoly_of_eventually_bounds hΔ hlow hup,
    coeff_quotDim_affineHilbertPoly_of_eventually_bounds hlow hup,
    degree_eq_of_eventually_bounds hΔ hlow hup]
end Nikodym.LowerBound
