-- Prove2me | solution 3 for GlobalTheory.basisVal_basisMonomials
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:22.109492+00:00
-- url     : https://prove2.me/submissions/c884051f-7187-4b14-897c-89a717278e43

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
