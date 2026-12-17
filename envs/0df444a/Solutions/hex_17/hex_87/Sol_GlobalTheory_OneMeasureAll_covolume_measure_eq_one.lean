-- Prove2me | solution 1 for GlobalTheory.OneMeasureAll.covolume_measure_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:53.006372+00:00
-- url     : https://prove2.me/submissions/29a397cc-708e-40c2-8b71-c07f5d196462

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMeasureOfPublished
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_08.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_LevelSubgroupIndexBounded
import Definitions.hex_2e.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_HaarMeasureFundamentalDomainNeZeroOfCocompact
import Definitions.hex_28.hex_74.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_VolumeFundamentalDomainNeTopOfFiniteCovolume
import Definitions.hex_5c.hex_f3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CovolumeRatioEqIndex
import Definitions.hex_28.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_PlugPairs
import Definitions.hex_17.hex_07.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_LogMeasureRatioBounded
import Definitions.hex_9a.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ConstantSupremum_SupremumConstantLogBound
import Definitions.hex_71.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMeasureOfPrintsStatement
import Definitions.hex_3a.hex_f1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_NormalizedCovolumeEqOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_8a.hex_9c.Thm_GlobalTheory_T_covolume_ratio_eq_index
import Theorems.hex_ca.hex_49.Thm_GlobalTheory_T_fundamentalDomain_volume_ne_zero
import Theorems.hex_63.hex_76.Thm_GlobalTheory_T_level_subgroup_index_bounded
import Theorems.hex_d2.hex_57.Thm_GlobalTheory_T_log_lowestKTypeWeylDimension_le_of_sizeBounds
import Theorems.hex_eb.hex_60.Thm_GlobalTheory_T_log_measure_ratio_bounded
import Theorems.hex_f2.hex_c5.Thm_GlobalTheory_T_quotient_measure_lt_top_of_finite_covolume
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_7f.hex_7e.Thm_MainStatements_Tam_Plug_tamagawa_pairs_compatible
import Theorems.hex_9b.hex_5c.Thm_P2M_GlobalTheory_T_one_le_dimAt__77561fbd5bc8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.OneMeasureAll
namespace GlobalTheory.OneMeasureAll
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.OneMeasure D := by
  intro hP D Tu C t0 hC i P
  refine ⟨_root_.GlobalTheory.T.level_subgroup_index_bounded hP D Tu C t0 hC i P, fun τ => GlobalTheory.T.one_le_dimAt' D i τ, fun μ 𝓕 hF =>
    ⟨_root_.GlobalTheory.T.fundamentalDomain_volume_ne_zero hP D Tu C t0 hC i P μ 𝓕 hF, _root_.GlobalTheory.T.quotient_measure_lt_top_of_finite_covolume hP D Tu C t0 hC i P μ 𝓕 hF,
      _root_.GlobalTheory.T.covolume_ratio_eq_index hP D Tu C t0 hC i P μ 𝓕 hF, fun L hL =>
        ⟨fun τ => GlobalTheory.T.log_lowestKTypeWeylDimension_le_of_sizeBounds D i L hL τ, _root_.MainStatements.Tam.Plug.tamagawa_pairs_compatible hP D Tu C t0 hC i P μ 𝓕 hF L hL,
          _root_.GlobalTheory.T.log_measure_ratio_bounded hP D Tu C t0 hC i P μ 𝓕 hF L hL⟩⟩⟩
end GlobalTheory.OneMeasureAll
