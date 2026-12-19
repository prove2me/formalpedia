-- Prove2me | Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:36.73945+00:00
-- url     : https://prove2.me/theorems/83c1e742-984c-5ef4-bc65-02fbd9552585
-- title:
--   Block Diagonal Eq Levi Embedding
-- statement:
--   Definitions and structural lemmas for Block Diagonal Eq Levi Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/BlockDiagonalEqLeviEmbedding.lean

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


