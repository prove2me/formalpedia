-- Prove2me | Definitions.hex_86.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_MemOfTranslates
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_MemOfTranslates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T03:01:49.279607+00:00
-- url     : https://prove2.me/theorems/86459559-1ee8-598b-a26f-3fd8b7e80c76
-- title:
--   Mem Of Translates
-- statement:
--   Definitions and structural lemmas for Mem Of Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriBlocks/IwahoriCentralBorel/MemOfTranslates.lean

import Definitions.hex_e7.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_SimpleIn
import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_51.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_RestScalar
import Definitions.hex_4b.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphRank
import Definitions.hex_63.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CutIrr
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_28.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_PiHomExt
import Definitions.hex_b3.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriBlocks_IwahoriCentralBorel_LevLaws
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.IwahoriBlocks
open GlobalTheory.PRep GlobalTheory.SmGL Formalism.BasicNotions GlobalTheory.CuspRep
open scoped TensorProduct Classical
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.IwahoriBlocks
section Abs
variable {G H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Abs
section SlopeTestRemainingChoices
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (G1 K n)) [μ.IsHaarMeasure]
end SlopeTestRemainingChoices
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.IwahoriBlocks


