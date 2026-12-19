-- Prove2me | Definitions.hex_f7.hex_a7.Def_Development_AutomorphicArithmetic_TwistedTraces_TwistedIntertwinerFixedVectorsOfIrreducible
-- name    : Development_AutomorphicArithmetic_TwistedTraces_TwistedIntertwinerFixedVectorsOfIrreducible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:09:18.937979+00:00
-- url     : https://prove2.me/theorems/f7a7b201-a6b7-5437-b8dc-8b8a32c4a58a
-- title:
--   Twisted Intertwiner Fixed Vectors Of Irreducible
-- statement:
--   Definitions and structural lemmas for Twisted Intertwiner Fixed Vectors Of Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TwistedIntertwinerFixedVectorsOfIrreducible.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_23.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionApplyEquivariantEq
import Definitions.hex_67.hex_8c.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionInvariantAndCommutingReps
import Definitions.hex_23.hex_9b.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalFixedVectorsIsotypicOfIrreducib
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


