-- Prove2me | solution 4 for GlobalTheory.basisVal_basisMonomials
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:10:01.747663+00:00
-- url     : https://prove2.me/submissions/0a620caa-ab93-4f3d-b7e6-ed804fe7a298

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
open MvPolynomial Module
variable {R Γ₀ ι κ σ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀) {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (b : Basis ι R M)
theorem solution (f : MvPolynomial σ R) :
    basisVal v (basisMonomials σ R) f = gaussVal v f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold basisVal; try unfold basisMonomials; try unfold gaussVal; first | rfl | ring | abel | norm_num | simp_all | grind)
