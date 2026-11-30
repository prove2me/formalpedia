-- Prove2me | Definitions.hex_cd.hex_12.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SatAvg
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SatAvg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:28.763991+00:00
-- url     : https://prove2.me/theorems/cd12663d-3e5f-5d30-ac2e-1fdde7cc41c2
-- title:
--   Sat Avg
-- statement:
--   Definitions and structural lemmas for Sat Avg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/SatAvg.lean

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_a0.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_Mac
import Definitions.hex_94.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_HlEval
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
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
section Aux3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F))
variable [BorelSpace (GL (Fin n) F)] [μ.IsHaarMeasure]
end Aux3


