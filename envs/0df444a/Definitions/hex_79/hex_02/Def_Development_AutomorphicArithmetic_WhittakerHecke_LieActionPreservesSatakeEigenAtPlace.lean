-- Prove2me | Definitions.hex_79.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesSatakeEigenAtPlace
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_LieActionPreservesSatakeEigenAtPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:06:46.781488+00:00
-- url     : https://prove2.me/theorems/7902a66e-d3a8-5aed-ae40-520b6a828390
-- title:
--   Lie Action Preserves Satake Eigen At Place
-- statement:
--   Definitions and structural lemmas for Lie Action Preserves Satake Eigen At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LieActionPreservesSatakeEigenAtPlace.lean

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTjCosetsFiniteCardLe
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


