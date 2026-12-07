-- Prove2me | Definitions.hex_8c.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FockOps
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FockOps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:28:32.963759+00:00
-- url     : https://prove2.me/theorems/8c0b1164-ce4a-5dcd-acc3-145602aaa33f
-- title:
--   Fock Ops
-- statement:
--   Definitions and structural lemmas for Fock Ops, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/FockOps.lean

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_f6.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FockEx
import Definitions.hex_9a.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FkD
import Definitions.hex_83.hex_61.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FkLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.Fo
def stab {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (δ : F) :
    Subalgebra ℂ (Module.End ℂ (S4 F)) where
  carrier := {T | ∀ φ ∈ Fock δ, T φ ∈ Fock δ}
  mul_mem' := fun ha hb φ h => ha _ (hb φ h)
  add_mem' := fun ha hb φ h => Submodule.add_mem _ (ha φ h) (hb φ h)
  algebraMap_mem' := fun c φ h => by
    rw [Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c h
end UpperTheory.ConvolutionTheory.R2.Fo


