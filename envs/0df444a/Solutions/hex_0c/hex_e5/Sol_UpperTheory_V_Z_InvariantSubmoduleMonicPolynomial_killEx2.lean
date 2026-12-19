-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.killEx2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T03:45:38.172407+00:00
-- url     : https://prove2.me/submissions/b68fb551-468a-4ec3-8485-b2630f319185

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_8e.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_KillEx
import Definitions.hex_04.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ParEx
import Definitions.hex_63.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_KillEx2
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_c0.hex_c2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SE
import Theorems.hex_68.hex_03.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ci
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_69.hex_f6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SE
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ea.hex_22.Thm_UpperTheory_ConvolutionTheory_Ci_killEx_listed
import Theorems.hex_6e.hex_ea.Thm_UpperTheory_ConvolutionTheory_Dp_parEx
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci PositivityTheory.Rg.Fx
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution :
    KillEx2 := by
  intro F E _ _ _ _ _ _ _ n SE SF hS B B' _ _ b b' hb hb' L t hc h h'
  exact UpperTheory.ConvolutionTheory.Ci.killEx_listed UpperTheory.ConvolutionTheory.Dp.parEx F E n SE SF hS B B' b b' hb hb' L t hc h h'
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
