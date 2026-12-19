-- Prove2me | Definitions.hex_c7.hex_62.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZCSuccEqAndEnvelopingActionCompatible
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ZCSuccEqAndEnvelopingActionCompatible
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:05:48.291294+00:00
-- url     : https://prove2.me/theorems/c762ac19-fa4f-5c46-853c-3ce963feeb5d
-- title:
--   ZCSucc Eq And Enveloping Action Compatible
-- statement:
--   Definitions and structural lemmas for ZCSucc Eq And Enveloping Action Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZCSuccEqAndEnvelopingActionCompatible.lean

import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ZSpec
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C


