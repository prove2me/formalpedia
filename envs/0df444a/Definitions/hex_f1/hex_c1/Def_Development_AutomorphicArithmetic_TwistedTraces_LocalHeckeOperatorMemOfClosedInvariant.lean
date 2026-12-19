-- Prove2me | Definitions.hex_f1.hex_c1.Def_Development_AutomorphicArithmetic_TwistedTraces_LocalHeckeOperatorMemOfClosedInvariant
-- name    : Development_AutomorphicArithmetic_TwistedTraces_LocalHeckeOperatorMemOfClosedInvariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:02:10.142704+00:00
-- url     : https://prove2.me/theorems/f1c129de-43a2-5663-814e-2dda4c80a08f
-- title:
--   Local Hecke Operator Mem Of Closed Invariant
-- statement:
--   Definitions and structural lemmas for Local Hecke Operator Mem Of Closed Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/LocalHeckeOperatorMemOfClosedInvariant.lean

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C


