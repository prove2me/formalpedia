-- Prove2me | Definitions.hex_9a.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ComapIrreducible
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ComapIrreducible
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:53:24.425936+00:00
-- url     : https://prove2.me/theorems/9aaf7d2e-31c7-51f8-90c7-61117f9ada7c
-- title:
--   Comap Irreducible
-- statement:
--   Definitions and structural lemmas for Comap Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ComapIrreducible.lean

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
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


