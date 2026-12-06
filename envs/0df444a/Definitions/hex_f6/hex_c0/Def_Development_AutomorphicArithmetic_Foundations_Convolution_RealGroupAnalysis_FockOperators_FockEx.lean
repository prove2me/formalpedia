-- Prove2me | Definitions.hex_f6.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FockEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FockEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:06:24.716601+00:00
-- url     : https://prove2.me/theorems/f6c07215-ba8c-521a-a731-999eb6f5ae18
-- title:
--   Fock Ex
-- statement:
--   Definitions and structural lemmas for Fock Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/FockEx.lean

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_e0.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FkBasic
import Definitions.hex_f5.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_GaussMem
import Definitions.hex_93.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_QuaternaryFormPolarization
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
section SlopeTestRemainingChoices
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def PF (δ : F) (O : Ops F) (f : V4 F → ℂ) : Prop :=
  ∃ Λ m, ∃ φ ∈ O.Fk (Vac δ ⊓ Fix δ Λ) m, φ.1 = f
end SlopeTestRemainingChoices
end UpperTheory.ConvolutionTheory.R2.Fo


