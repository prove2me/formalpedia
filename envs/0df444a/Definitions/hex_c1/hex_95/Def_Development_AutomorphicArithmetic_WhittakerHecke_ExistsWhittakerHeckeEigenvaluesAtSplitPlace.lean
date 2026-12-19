-- Prove2me | Definitions.hex_c1.hex_95.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtSplitPlace
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtSplitPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:16:06.557304+00:00
-- url     : https://prove2.me/theorems/c1958ed2-fa87-506b-a001-07809d46a9dd
-- title:
--   Exists Whittaker Hecke Eigenvalues At Split Place
-- statement:
--   Definitions and structural lemmas for Exists Whittaker Hecke Eigenvalues At Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsWhittakerHeckeEigenvaluesAtSplitPlace.lean

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerFunctionContinuousBoundedEquivariant
import Definitions.hex_9b.hex_0c.Def_Development_AutomorphicArithmetic_WhittakerHecke_RankinSelbergLocalGeneratingSeriesIdentity
import Definitions.hex_66.hex_26.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigAtCmDatumOperatorOfEigAt
import Definitions.hex_32.hex_a4.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigenformShintaniFormulaAtPlace
import Definitions.hex_da.hex_30.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigenformCentralUniformizerEqSatakeProduct
import Definitions.hex_20.hex_46.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleEmbeddingUniformizerOfSplitPlacePair
import Definitions.hex_4f.hex_21.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsLocalCharacterOfSplitPairRat
import Definitions.hex_03.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_LcLaws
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
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder


