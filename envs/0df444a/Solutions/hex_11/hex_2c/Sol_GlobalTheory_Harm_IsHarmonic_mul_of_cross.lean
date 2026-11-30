-- Prove2me | solution 1 for GlobalTheory.Harm.IsHarmonic.mul_of_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:50:58.408546+00:00
-- url     : https://prove2.me/submissions/d830b98a-47ce-482c-88e0-7ed5c4fa09b0

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_Harm_laplacian_mul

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
namespace IsHarmonic
theorem _root_.solution {P Q : Poly R T p q κ} (hP : IsHarmonic P) (hQ : IsHarmonic Q)
    (h : ∀ t a b, cross t a b P Q = 0) (h' : ∀ t a b, cross t a b Q P = 0) :
    IsHarmonic (P * Q) := fun t a b => by
  rw [laplacian_mul, hP, hQ, h, h']; simp
end IsHarmonic
end GlobalTheory.Harm
