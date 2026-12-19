-- Prove2me | Definitions.hex_3f.hex_d1.Def_Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactIntegralUnipotentNormFinite
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_MaximalCompactIntegralUnipotentNormFinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:08:25.793483+00:00
-- url     : https://prove2.me/theorems/3fd17ed6-5adf-52fe-8147-be75a6a634b6
-- title:
--   Maximal Compact Integral Unipotent Norm Finite
-- statement:
--   Definitions and structural lemmas for Maximal Compact Integral Unipotent Norm Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MaximalCompactIntegralUnipotentNormFinite.lean

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_e8.hex_df.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurePreservingIdeleScaleAndConjOnMaximalCompa
import Definitions.hex_40.hex_af.Def_Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatRowLintegralAbsPowBounded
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


