-- Prove2me | Definitions.hex_95.hex_a8.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerScalarMulEqCentralCharSqMul
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_WhittakerScalarMulEqCentralCharSqMul
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:00:15.424924+00:00
-- url     : https://prove2.me/theorems/95a86d91-ce04-52c7-bfd8-14ce6ec323bc
-- title:
--   Whittaker Scalar Mul Eq Central Char Sq Mul
-- statement:
--   Definitions and structural lemmas for Whittaker Scalar Mul Eq Central Char Sq Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerScalarMulEqCentralCharSqMul.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)


