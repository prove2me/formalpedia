-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.chiT_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:54.854713+00:00
-- url     : https://prove2.me/submissions/e54dc083-0157-4eeb-b317-a61d21adac62

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
theorem solution {k O : Type} [Field k] [CommRing O] (χ : O →+* k) (c : k) (a : O) :
    chiT χ (c ⊗ₜ[ℤ] a) = c * χ a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
