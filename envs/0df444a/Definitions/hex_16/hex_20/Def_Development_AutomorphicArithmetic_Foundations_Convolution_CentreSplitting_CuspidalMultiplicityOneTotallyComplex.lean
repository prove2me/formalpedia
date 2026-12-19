-- Prove2me | Definitions.hex_16.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CuspidalMultiplicityOneTotallyComplex
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CuspidalMultiplicityOneTotallyComplex
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:26:23.552587+00:00
-- url     : https://prove2.me/theorems/1620fe3e-e73e-5e1d-ba65-23618edef9d4
-- title:
--   Cuspidal Multiplicity One Totally Complex
-- statement:
--   Definitions and structural lemmas for Cuspidal Multiplicity One Totally Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/CuspidalMultiplicityOneTotallyComplex.lean

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_f9.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_OrthOrIso
import Definitions.hex_b5.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_IsoIff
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


