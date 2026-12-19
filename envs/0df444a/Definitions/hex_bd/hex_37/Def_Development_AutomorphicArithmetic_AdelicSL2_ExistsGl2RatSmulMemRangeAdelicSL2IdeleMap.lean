-- Prove2me | Definitions.hex_bd.hex_37.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap
-- name    : Development_AutomorphicArithmetic_AdelicSL2_ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:05:10.031459+00:00
-- url     : https://prove2.me/theorems/bd37573b-5ad0-56f1-ab2f-32bcc5ce6e62
-- title:
--   Exists Gl2 Rat Smul Mem Range Adelic SL2 Idele Map
-- statement:
--   Definitions and structural lemmas for Exists Gl2 Rat Smul Mem Range Adelic SL2 Idele Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap.lean

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.Fb
open scoped Classical ENNReal NNReal


