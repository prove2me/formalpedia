-- Prove2me | Definitions.hex_a3.hex_99.Def_Development_AutomorphicArithmetic_TwistedTraces_LeClosureSpanAllOfCommutingUnitaryReps
-- name    : Development_AutomorphicArithmetic_TwistedTraces_LeClosureSpanAllOfCommutingUnitaryReps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:10:55.16494+00:00
-- url     : https://prove2.me/theorems/a399e29f-eb47-5bdc-b42f-8b13c38364b3
-- title:
--   Le Closure Span All Of Commuting Unitary Reps
-- statement:
--   Definitions and structural lemmas for Le Closure Span All Of Commuting Unitary Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/LeClosureSpanAllOfCommutingUnitaryReps.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_97.hex_58.Def_Development_AutomorphicArithmetic_TwistedTraces_CommutingSmoothIrreducibleFixedVectors
import Definitions.hex_cb.hex_e4.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsCompactOpenFamilyInfFixedNeBot
import Definitions.hex_23.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionApplyEquivariantEq
import Definitions.hex_67.hex_8c.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionInvariantAndCommutingReps
import Definitions.hex_54.hex_50.Def_Development_AutomorphicArithmetic_TwistedTraces_TrOnRestrictAndEqOfMapsInto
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


