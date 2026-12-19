-- Prove2me | Definitions.hex_62.hex_4f.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicIntersectionProductEq
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IsotypicIntersectionProductEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:09:24.496477+00:00
-- url     : https://prove2.me/theorems/624fd9cc-a16c-574a-bb65-74f1139ccf39
-- title:
--   Isotypic Intersection Product Eq
-- statement:
--   Definitions and structural lemmas for Isotypic Intersection Product Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IsotypicIntersectionProductEq.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_40.hex_ab.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicComponentProductOfSmoothReps
import Definitions.hex_28.hex_5d.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicSubmoduleProductDecomposition
import Definitions.hex_f0.hex_46.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsScalarOfTwistedIntertwinerCommutingAlgebra
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicSubspaceProductClosed
import Definitions.hex_7f.hex_f0.Def_Development_AutomorphicArithmetic_TwistedTraces_MemFixedVectorsOfProductOfCompactOpen
import Definitions.hex_8d.hex_38.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceRestrictEqOfHasFinTrace
import Definitions.hex_54.hex_50.Def_Development_AutomorphicArithmetic_TwistedTraces_TrOnRestrictAndEqOfMapsInto
import Definitions.hex_67.hex_8c.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionInvariantAndCommutingReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf


