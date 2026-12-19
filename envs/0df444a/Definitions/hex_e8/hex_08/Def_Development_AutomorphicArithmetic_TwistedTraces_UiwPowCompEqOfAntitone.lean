-- Prove2me | Definitions.hex_e8.hex_08.Def_Development_AutomorphicArithmetic_TwistedTraces_UiwPowCompEqOfAntitone
-- name    : Development_AutomorphicArithmetic_TwistedTraces_UiwPowCompEqOfAntitone
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:02:23.358194+00:00
-- url     : https://prove2.me/theorems/e8085063-1c80-5dd3-9b5e-9039e4728985
-- title:
--   Uiw Pow Comp Eq Of Antitone
-- statement:
--   Definitions and structural lemmas for Uiw Pow Comp Eq Of Antitone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/UiwPowCompEqOfAntitone.lean

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_8f.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
import Definitions.hex_4e.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_UiwPow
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
open scoped InnerProductSpace


