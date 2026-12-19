-- Prove2me | Definitions.hex_1f.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:55:49.456827+00:00
-- url     : https://prove2.me/theorems/1f95dada-a067-50b0-b911-7cc0d449dc49
-- title:
--   Rho Loc
-- statement:
--   Definitions and structural lemmas for Rho Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/RhoLoc.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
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


