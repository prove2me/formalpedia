-- Prove2me | solution 3 for GlobalTheory.gaussVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:52:21.35719+00:00
-- url     : https://prove2.me/submissions/e95e5f86-e467-4153-a076-5bda2d6f9d5b

import Mathlib
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TensorContentEqPolyContentScalarCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
noncomputable section
open scoped NNReal TensorProduct
open MvPolynomial
variable {R S Γ₀ σ τ : Type*} [CommRing R] [CommRing S] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀)
theorem solution (f g : MvPolynomial σ R) :
    gaussVal v (f * g) = gaussVal v f * gaussVal v g := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
