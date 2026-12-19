-- Prove2me | Definitions.hex_e4.hex_6d.Def_Development_AutomorphicArithmetic_AdelicSL2_IsFundamentalDomainImageSl2DomainProdIdeles
-- name    : Development_AutomorphicArithmetic_AdelicSL2_IsFundamentalDomainImageSl2DomainProdIdeles
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:28:23.505571+00:00
-- url     : https://prove2.me/theorems/e46d42f9-8b7b-572c-81d0-b56c81da10e1
-- title:
--   Is Fundamental Domain Image Sl2 Domain Prod Ideles
-- statement:
--   Definitions and structural lemmas for Is Fundamental Domain Image Sl2 Domain Prod Ideles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicSL2/IsFundamentalDomainImageSl2DomainProdIdeles.lean

import Definitions.hex_5b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_MeasurableSetUS
import Definitions.hex_73.hex_0f.Def_Development_AutomorphicArithmetic_AdelicSL2_IsOpenEmbeddingProjection
import Definitions.hex_bd.hex_37.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsGl2RatSmulMemRangeAdelicSL2IdeleMap
import Definitions.hex_e6.hex_54.Def_Development_AutomorphicArithmetic_AdelicSL2_EqSl2RatMulOfGl2RatSmulAdelicSL2IdeleMapEq
import Definitions.hex_5e.hex_02.Def_Development_AutomorphicArithmetic_AdelicSL2_ExistsHaarRestrictRangeSl2IdeleMapEqSmulProd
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
open scoped Pointwise Classical ENNReal NNReal


