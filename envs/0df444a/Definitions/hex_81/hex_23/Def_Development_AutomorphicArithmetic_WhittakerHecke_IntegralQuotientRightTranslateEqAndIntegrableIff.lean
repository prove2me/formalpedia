-- Prove2me | Definitions.hex_81.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralQuotientRightTranslateEqAndIntegrableIff
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_IntegralQuotientRightTranslateEqAndIntegrableIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:47:08.911389+00:00
-- url     : https://prove2.me/theorems/8123c78c-481a-59ea-9be2-95cd728bb7c8
-- title:
--   Integral Quotient Right Translate Eq And Integrable Iff
-- statement:
--   Definitions and structural lemmas for Integral Quotient Right Translate Eq And Integrable Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegralQuotientRightTranslateEqAndIntegrableIff.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW


