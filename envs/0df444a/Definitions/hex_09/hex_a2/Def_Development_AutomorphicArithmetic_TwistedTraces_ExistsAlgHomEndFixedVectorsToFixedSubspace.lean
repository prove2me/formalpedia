-- Prove2me | Definitions.hex_09.hex_a2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsAlgHomEndFixedVectorsToFixedSubspace
-- name    : Development_AutomorphicArithmetic_TwistedTraces_ExistsAlgHomEndFixedVectorsToFixedSubspace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:03:49.034152+00:00
-- url     : https://prove2.me/theorems/09a2e78b-6dc6-5c78-b00d-41e14fc8df6e
-- title:
--   Exists Alg Hom End Fixed Vectors To Fixed Subspace
-- statement:
--   Definitions and structural lemmas for Exists Alg Hom End Fixed Vectors To Fixed Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsAlgHomEndFixedVectorsToFixedSubspace.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_01.hex_6a.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsAlgHomEndIntertwiningMemAdjoin
import Definitions.hex_23.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionApplyEquivariantEq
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


