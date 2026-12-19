-- Prove2me | Definitions.hex_19.hex_d1.Def_Development_AutomorphicArithmetic_WhittakerHecke_ConjLieElementEmbedRotationEqTrigMatrix
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ConjLieElementEmbedRotationEqTrigMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:07:52.254327+00:00
-- url     : https://prove2.me/theorems/19d11f39-373a-55e8-93d2-702966cce2dc
-- title:
--   Conj Lie Element Embed Rotation Eq Trig Matrix
-- statement:
--   Definitions and structural lemmas for Conj Lie Element Embed Rotation Eq Trig Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ConjLieElementEmbedRotationEqTrigMatrix.lean

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_c2.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NzCont
import Definitions.hex_09.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CoordMk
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


