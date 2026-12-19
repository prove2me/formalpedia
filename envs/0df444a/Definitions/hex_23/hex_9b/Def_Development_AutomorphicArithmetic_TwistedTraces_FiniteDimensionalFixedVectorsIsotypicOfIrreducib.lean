-- Prove2me | Definitions.hex_23.hex_9b.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalFixedVectorsIsotypicOfIrreducib
-- name    : Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalFixedVectorsIsotypicOfIrreducib
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:04:15.817835+00:00
-- url     : https://prove2.me/theorems/239ba5f8-f13f-5154-8198-7d49e2683416
-- title:
--   Finite Dimensional Fixed Vectors Isotypic Of Irreducib
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Fixed Vectors Isotypic Of Irreducib, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalFixedVectorsIsotypicOfIrreducib.lean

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


