-- Prove2me | solution 1 for GlobalTheory.LiftLevel.OffTens.partAt_finW_off_mem_hatA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:10.383622+00:00
-- url     : https://prove2.me/submissions/a5f0466c-f203-4369-af1a-cfc117e8e8ed

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_8f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledTensorLatticeLeCompletedHomLatticeOffPlace
import Definitions.hex_3b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftedTensorLatticePartMemLiftGroupPoints
import Definitions.hex_de.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedMatrixGroupOfLocalMultiplier
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplierShiftedLatticeAwayFromPlaces
import Definitions.hex_17.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteAdeleOfSplitPlacesIdempotentSum
import Definitions.hex_b9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffIdempotentFinitePointMemCompletedTensorLattic
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c6.hex_e2.Thm_GlobalTheory_Dict_CoverFourier_smul_mem_tens
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_0e.hex_f1.Thm_GlobalTheory_HatPoint_mem_hatA_of_div
import Theorems.hex_e5.hex_c6.Thm_GlobalTheory_IdemSumFinAdele_exists_finAdele_of_idemSum
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_4a.hex_af.Thm_GlobalTheory_Ker_HatLat_smul_mem_tens
import Theorems.hex_87.hex_9f.Thm_GlobalTheory_Ker_LevEig_one_mem_intAf
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_6c.hex_3c.Thm_GlobalTheory_LiftLevel_TrOff_partAt_gm
import Theorems.hex_78.hex_48.Thm_GlobalTheory_LiftLevel_smul_mem_tens
import Theorems.hex_80.hex_12.Thm_GlobalTheory_SW_DblAdm_smul_mem_tens
import Theorems.hex_7e.hex_2c.Thm_GlobalTheory_SW_HeckeId_Hyp_eq_of_le
import Theorems.hex_29.hex_5d.Thm_GlobalTheory_SW_Nbr_SD_eq_of_le
import Theorems.hex_27.hex_ff.Thm_GlobalTheory_SW_PhiNorm_smul_mem_smul
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_5d.hex_2b.Thm_GlobalTheory_TrOffShift_algebraMap_mem_conjI
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LiftLevel GlobalTheory.LiftLevel.OffTens
namespace GlobalTheory.LiftLevel.OffTens
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D), IsIdemSum e (Pg ∪ Q) → ∀ (L : Lt D.host.E T.rank) (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E), y ∈ tens (stdL D.host.E S.rank) L → GlobalTheory.LiftLevel.partAt (1 - e - cA D e) (finW S T y) ∈ hatA S T (tens (stdL D.host.E S.rank) (GlobalTheory.LiftLevel.liftI Pg Q • L)) := by
  intro D S T Pg Q e he L y hy
  classical
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := GlobalTheory.IdemSumFinAdele.exists_finAdele_of_idemSum D _ e he
  have hf : 1 - e - cA D e = 1 - algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 σ) := by rw [hσ]; ring
  have hW : finW S T y = GlobalTheory.LiftLevel.TrOff.gm S T 1 y := rfl
  rw [hf, hW, GlobalTheory.LiftLevel.TrOff.partAt_gm, mul_one]
  have hO : ∀ (c : 𝓞 D.host.F), ∀ z ∈ tens (stdL D.host.E S.rank) (GlobalTheory.LiftLevel.liftI Pg Q • L),
      (algebraMap D.host.F D.host.E (c : D.host.F)) • z ∈ tens (stdL D.host.E S.rank) (GlobalTheory.LiftLevel.liftI Pg Q • L) :=
    fun c z hz => GlobalTheory.Ker.HatLat.smul_mem_tens _ _ (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) c) hz
  have hγ : (1 - σ) ∈ intAf D.host.F := by
    intro w
    rw [map_sub, map_one]
    by_cases hw : ∃ PP ∈ Pg ∪ Q, HeightOneSpectrum.under (𝓞 D.host.F) PP = w
    · obtain ⟨PP, hPP, rfl⟩ := hw
      rw [hσ1 PP hPP, sub_self]; exact zero_mem _
    · push_neg at hw
      rw [hσ0 w hw, sub_zero]; exact GlobalTheory.LatVac.one_mem_intAf _ w
  refine GlobalTheory.HatPoint.mem_hatA_of_div D S T _ hO _ hγ _ fun w => ?_
  by_cases hw : ∃ PP ∈ Pg ∪ Q, HeightOneSpectrum.under (𝓞 D.host.F) PP = w
  · left
    obtain ⟨PP, hPP, rfl⟩ := hw
    rw [map_sub, map_one, hσ1 PP hPP, sub_self]
  · right
    push_neg at hw
    have hex : ∀ PP ∈ Pg ∪ Q, ∃ s : 𝓞 D.host.F,
        algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s ∈ PP.asIdeal ∧ s ∉ w.asIdeal := by
      intro PP hPP
      by_contra hcon
      push_neg at hcon
      apply hw PP hPP
      have hle : (HeightOneSpectrum.under (𝓞 D.host.F) PP).asIdeal ≤ w.asIdeal := fun s hs => hcon s hs
      exact HeightOneSpectrum.ext ((HeightOneSpectrum.isMaximal _).eq_of_le w.isPrime.ne_top hle)
    choose! tf htf1 htf2 using hex
    refine ⟨∏ PP ∈ Pg ∪ Q, tf PP, ?_, ?_⟩
    · exact (Submonoid.prod_mem w.asIdeal.primeCompl fun c hc => htf2 c hc : _)
    · have hmem : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (∏ PP ∈ Pg ∪ Q, tf PP) ∈ GlobalTheory.LiftLevel.liftI Pg Q := by
        rw [map_prod]
        exact Ideal.prod_mem_prod fun PP hPP =>
          GlobalTheory.TrOffShift.algebraMap_mem_conjI (D := D) _ _ (htf1 PP hPP)
      exact GlobalTheory.LiftLevel.smul_mem_tens (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) (∏ PP ∈ Pg ∪ Q, tf PP))
        (fun u hu => Submodule.smul_mem_smul hmem hu) hy
end GlobalTheory.LiftLevel.OffTens
