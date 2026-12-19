-- Prove2me | Definitions.hex_81.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_TenSpan
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_TenSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:12:55.362698+00:00
-- url     : https://prove2.me/theorems/816f3c9c-53f0-5404-a761-3dd207861095
-- title:
--   Ten Span
-- statement:
--   Definitions and structural lemmas for Ten Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/TenSpan.lean

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_eb.hex_57.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_FockGen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ee.hex_ac.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_sf
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical nonZeroDivisors
noncomputable section
namespace UpperTheory.ConvolutionTheory.R2.I
section Fin
variable {F : Type} [Field F] [NumberField F] (v : P F)
def sf (x : Kv v) : Af F := (sg v x).2
def rm (x : Af F) : Af F := x - sf v (x v)
variable (θ : Kv v)
def mF (y : Fin 4 → Af F) : M2 v :=
  !![y 1 v, y 2 v + y 3 v * θ; y 2 v - y 3 v * θ, y 0 v]
def co (m : M2 v) : Fin 4 → Kv v :=
  ![m 1 1, m 0 0, (m 0 1 + m 1 0) / 2, (m 0 1 - m 1 0) / (2 * θ)]
end Fin
section Main
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (v : P F)
end Main
end UpperTheory.ConvolutionTheory.R2.I
end


