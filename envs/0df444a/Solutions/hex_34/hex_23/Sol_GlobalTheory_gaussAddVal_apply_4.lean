-- Prove2me | solution 4 for GlobalTheory.gaussAddVal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:53.809367+00:00
-- url     : https://prove2.me/submissions/c0c175b5-b8cb-4ef7-bda3-c159e2ad7bac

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
variable {R Γ σ τ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ]
  (v : AddValuation R Γ)
theorem solution (f : MvPolynomial σ R) :
    gaussAddVal v f = f.support.inf fun m => v (coeff m f) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold gaussAddVal; try unfold f.support.inf; try unfold coeff; first | rfl | simp_all | ring | omega | grind | aesop)
