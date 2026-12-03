-- Prove2me | Definitions.hex_0f.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandId
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandId
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:04.104405+00:00
-- url     : https://prove2.me/theorems/0f2771fb-9ae7-5db9-9fb0-d3e61a1ca6da
-- title:
--   Sand Id
-- statement:
--   Definitions and structural lemmas for Sand Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SandId.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_2f.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandPS
import Definitions.hex_4e.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ConstTerm
import Definitions.hex_00.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SetIntegralCosets
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
section SlopeTestRemainingChoices
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
end SlopeTestRemainingChoices
section Aux2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F))
end Aux2


