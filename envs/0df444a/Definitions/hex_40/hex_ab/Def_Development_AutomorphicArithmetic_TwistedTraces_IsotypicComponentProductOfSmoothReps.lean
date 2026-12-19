-- Prove2me | Definitions.hex_40.hex_ab.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicComponentProductOfSmoothReps
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IsotypicComponentProductOfSmoothReps
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:06:31.833241+00:00
-- url     : https://prove2.me/theorems/40ab57ac-a44e-5548-9d33-7d7fc2381be1
-- title:
--   Isotypic Component Product Of Smooth Reps
-- statement:
--   Definitions and structural lemmas for Isotypic Component Product Of Smooth Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IsotypicComponentProductOfSmoothReps.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_67.hex_8c.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionInvariantAndCommutingReps
import Definitions.hex_ab.hex_96.Def_Development_AutomorphicArithmetic_TwistedTraces_InfFixedLeSpanFixOfDenseSpanAll
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsAlgHomEndFixedVectorsToFixedSubspace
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


