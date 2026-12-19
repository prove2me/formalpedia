-- Prove2me | Definitions.hex_44.hex_e2.Def_Development_AutomorphicArithmetic_WhittakerHecke_EmbedGL2DiagMulUnipotentThetaEq
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_EmbedGL2DiagMulUnipotentThetaEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:04:24.739674+00:00
-- url     : https://prove2.me/theorems/44e2b91b-f6a7-504d-84d5-7111ff0a4642
-- title:
--   Embed GL2 Diag Mul Unipotent Theta Eq
-- statement:
--   Definitions and structural lemmas for Embed GL2 Diag Mul Unipotent Theta Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EmbedGL2DiagMulUnipotentThetaEq.lean

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical


