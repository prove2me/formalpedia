-- Prove2me | solution 1 for GlobalTheory.Harm.laplacian_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:25:09.613122+00:00
-- url     : https://prove2.me/submissions/b6f46c15-43b7-4c2e-ab56-1583d5156b07

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (a : Fin p) (b : Fin q) (P Q : Poly R T p q κ) :
    laplacian t a b (P * Q) =
      laplacian t a b P * Q + P * laplacian t a b Q + cross t a b P Q + cross t a b Q P := by
  simp only [laplacian_apply, cross, pderiv_mul, map_add, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring
end GlobalTheory.Harm
