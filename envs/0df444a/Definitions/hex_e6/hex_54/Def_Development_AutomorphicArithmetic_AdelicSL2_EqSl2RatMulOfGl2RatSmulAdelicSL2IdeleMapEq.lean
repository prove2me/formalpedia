-- Prove2me | Definitions.hex_e6.hex_54.Def_Development_AutomorphicArithmetic_AdelicSL2_EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq
-- name    : Development_AutomorphicArithmetic_AdelicSL2_EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:05:50.580865+00:00
-- url     : https://prove2.me/theorems/e654f785-b647-5641-b6f1-2f3785dff6ab
-- title:
--   Eq Sl2 Rat Mul Of Gl2 Rat Smul Adelic SL2 Idele Map Eq
-- statement:
--   Definitions and structural lemmas for Eq Sl2 Rat Mul Of Gl2 Rat Smul Adelic SL2 Idele Map Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq.lean

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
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


