-- Prove2me | solution 1 for GlobalTheory.BcFib.tendsto_sieg_sub_vdmVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:27:08.25809+00:00
-- url     : https://prove2.me/submissions/17059ff4-1533-46a9-9e36-aacd944caebf

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeVandermondeSumStatement
import Definitions.hex_90.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClassStatement
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelVandermondeLimitVolume
import Theorems.hex_da.hex_d1.Thm_GlobalTheory_BcFib_sieg_sub_vdmVal
import Theorems.hex_91.hex_65.Thm_GlobalTheory_BcFib_chern_invForm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_T_arithmetic_degree_vandermonde_sum
import Theorems.hex_95.hex_4f.Thm_GlobalTheory_T_vandermonde_chern_curve_class
import Theorems.hex_23.hex_02.Thm_GlobalTheory_T_weights_sum_to_volume_proportional
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory GlobalTheory.BcFib
namespace GlobalTheory.BcFib
theorem _root_.solution : Hypotheses2 → HypothesesH → RegularAlteration → GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.Ch2HodgeVanishes →
    OnObj fun _ O _ _ _ _ => Tendsto (fun R : ℝ => sieg O.Y ∅ R - vdmVal O.Y R) atTop (𝓝 (O.Y.vol * bcFl O.Y)) := by
  intro h2 hH hR _ D O hc hf A T H hr
  have hP := (GlobalTheory.T.weights_sum_to_volume_proportional h2 hH D O hc hf A T H hr).2.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR2
  rw [sieg_sub_vdmVal, GlobalTheory.T.arithmetic_degree_vandermonde_sum h2 hH hR D O hc hf A T H hr R hR2, GlobalTheory.T.vandermonde_chern_curve_class h2 hH hR D O hc hf A T H hr R hR2,
    chern_invForm _ hP]
end GlobalTheory.BcFib
