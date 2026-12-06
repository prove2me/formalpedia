-- Prove2me | Definitions.hex_b6.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XaCommCoord
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XaCommCoord
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:40:12.961723+00:00
-- url     : https://prove2.me/theorems/b669c492-2b60-5237-81ce-4e1aec3ac9e4
-- title:
--   Xa Comm Coord
-- statement:
--   Definitions and structural lemmas for Xa Comm Coord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/XaCommCoord.lean

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_f6.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CwShift
import Definitions.hex_cf.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_PForm
import Definitions.hex_09.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CoordMk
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
section Abstract
variable {A : Type*} [Ring A] [Algebra ℂ A]
def Xa (θ : ℂ) (x : Fin 4 → A) : Fin 2 → Fin 2 → A :=
  ![![x 1, x 2 + θ • x 3], ![x 2 - θ • x 3, x 0]]
noncomputable def Da (θ : ℂ) (d : Fin 4 → A) : Fin 2 → Fin 2 → A :=
  ![![d 1, (2 : ℂ)⁻¹ • (d 2 + θ⁻¹ • d 3)], ![(2 : ℂ)⁻¹ • (d 2 - θ⁻¹ • d 3), d 0]]
end Abstract


