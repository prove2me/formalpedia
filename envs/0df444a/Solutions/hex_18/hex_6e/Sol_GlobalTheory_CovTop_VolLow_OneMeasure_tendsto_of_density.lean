-- Prove2me | solution 1 for GlobalTheory.CovTop.VolLow.OneMeasure.tendsto_of_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:00:58.582492+00:00
-- url     : https://prove2.me/submissions/a6392ed1-bb66-4b8a-906d-1669b29bde81

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_97.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureDetOneFactorNearIdentityLe
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMeasureUnitaryDetOneFactorNearIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_30.Thm_Formalism_FourierDecayAlt_P_LagrangeExtraction_norm_le_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_c4.hex_c1.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_exists_density__3bdf3fbd8cf6
import Theorems.hex_02.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__CD_ballU_lt_top_1e0ba7e20666
import Theorems.hex_81.hex_5d.Thm_P2M_Formalism_BasicNotions_Examples__CD_ballU_pos_9cb43a7a02ab
import Theorems.hex_0e.hex_40.Thm_P2M_Formalism_BasicNotions_Examples__CD_isOpen_ballU_9cf18b3e43f2
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_4a.hex_df.Thm_UpperTheory_Reformulated_B_Qk34_norm_le_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolLow GlobalTheory.CovTop.VolLow.OneMeasure
open Filter Topology
open scoped Matrix.Norms.Operator
namespace GlobalTheory.CovTop.VolLow.OneMeasure
theorem _root_.solution {p q : ℕ} (m : Measure (UpqT p q)) (hH : m.IsHaarMeasure) (lam : Measure (lieU p q))
    (hlam : lam.IsAddHaarMeasure) (c : ℝ≥0∞)
    (ht : Tendsto (fun r : ℝ => m {g | ∃ X ∈ ballU p q r, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)} / lam (ballU p q r)) (𝓝[>] 0) (𝓝 c))
    (S : ℝ → Set (lieU p q)) (hm : ∀ r, MeasurableSet (S r))
    (hS : ∀ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), S r ⊆ ballU p q δ)
    (h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), lam (S r) ≠ 0) :
    Tendsto (fun r : ℝ => m {g | ∃ X ∈ S r, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)} / lam (S r)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨c', -, -, h⟩ := (Examples₂.CD.chart p q).exists_density' (Examples₂.CD.finDimLie p q) _ (Examples₂.CD.instBorelLie p q) _
    (Examples₂.CD.instBorelU p q) (Examples₂.CD.instTopGroupU p q) m hH lam hlam
  have h1 := h (ballU p q) (fun r => (Examples₂.CD.isOpen_ballU p q r).measurableSet)
    (fun δ hδ => by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr X hX
      exact lt_of_le_of_lt (Examples₂.CD.norm_le_sum p q X) (lt_trans hX hr.2))
    (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨(Examples₂.CD.ballU_pos p q lam hr).ne', (Examples₂.CD.ballU_lt_top p q lam r).ne⟩)
  have hcc : c' = c := tendsto_nhds_unique h1 ht
  subst hcc
  exact h S hm
    (fun δ hδ => by
      filter_upwards [hS δ hδ] with r hr X hX
      exact lt_of_le_of_lt (Examples₂.CD.norm_le_sum p q X) (hr hX))
    (by
      filter_upwards [h0, hS 1 one_pos] with r hr hr1
      exact ⟨hr, ne_top_of_le_ne_top (Examples₂.CD.ballU_lt_top p q lam 1).ne (measure_mono hr1)⟩)
end GlobalTheory.CovTop.VolLow.OneMeasure
