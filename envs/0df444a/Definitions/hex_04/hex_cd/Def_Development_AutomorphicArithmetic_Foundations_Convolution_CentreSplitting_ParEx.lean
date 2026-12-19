-- Prove2me | Definitions.hex_04.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ParEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ParEx
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:40:39.631804+00:00
-- url     : https://prove2.me/theorems/04cd8f99-85b7-5b2a-a05f-8862e0d1be62
-- title:
--   Par Ex
-- statement:
--   Definitions and structural lemmas for Par Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ParEx.lean

import Definitions.hex_c4.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SInfEx
import Definitions.hex_e2.hex_61.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatEx
import Definitions.hex_85.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatUnit
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_95.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ASmooth
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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


