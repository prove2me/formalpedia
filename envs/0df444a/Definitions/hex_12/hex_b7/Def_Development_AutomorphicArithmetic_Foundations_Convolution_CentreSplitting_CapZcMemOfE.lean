-- Prove2me | Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:02:43.174889+00:00
-- url     : https://prove2.me/theorems/12b77e91-4094-56fe-998a-63d86ebdb679
-- title:
--   Cap Zc Mem Of E
-- statement:
--   Definitions and structural lemmas for Cap Zc Mem Of E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/CapZcMemOfE.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_5f.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_JGenLinLie
import Definitions.hex_eb.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapHCMem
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
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V


