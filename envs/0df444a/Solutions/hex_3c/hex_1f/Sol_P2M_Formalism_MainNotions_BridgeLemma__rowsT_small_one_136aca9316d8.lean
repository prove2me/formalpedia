-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_one_136aca9316d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:45.37114+00:00
-- url     : https://prove2.me/submissions/e36f1a20-11a5-4416-807e-e98852966cf6

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {ι : Type*} [Fintype ι] (s : ι → ℝ) (T T' g : ℝ) (hT : 0 < T) (hT' : 0 < T') (hg : 0 < g)
    (hs : ∀ v, 0 < s v) (h : Real.sqrt (T * T' / g ^ 2) ^ Fintype.card ι ≤ ∏ v, 1 / s v) :
    ∏ v, min (T' * s v ^ 2) T' ≤ (4 * Real.sqrt (T' / T) * g) ^ Fintype.card ι := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (T * T' / g ^ 2) := ⟨_, rfl⟩
  rw [← hq] at h
  have hT0 : T ≠ 0 := hT.ne'
  have hg0 : g ≠ 0 := hg.ne'
  have hqpos : 0 < q := by
    rw [hq]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hT hT') (pow_pos hg 2))
  have hP : 0 < ∏ v, s v := Finset.prod_pos (fun v _ => hs v)
  have hinv : ∏ v, 1 / s v = (∏ v, s v)⁻¹ := by
    simp only [one_div, Finset.prod_inv_distrib]
  rw [hinv] at h
  have h2 : q ^ Fintype.card ι * ∏ v, s v ≤ 1 := by
    calc q ^ Fintype.card ι * ∏ v, s v ≤ (∏ v, s v)⁻¹ * ∏ v, s v :=
          mul_le_mul_of_nonneg_right h hP.le
      _ = 1 := inv_mul_cancel₀ hP.ne'
  have hv : ∀ v, min (T' * s v ^ 2) T' ≤ T' * s v := by
    intro v
    have hsv := hs v
    rcases le_total (s v) 1 with h1 | h1
    · calc min (T' * s v ^ 2) T' ≤ T' * s v ^ 2 := min_le_left _ _
        _ ≤ T' * s v := by
          apply mul_le_mul_of_nonneg_left _ hT'.le
          nlinarith
    · calc min (T' * s v ^ 2) T' ≤ T' := min_le_right _ _
        _ ≤ T' * s v := by nlinarith
  have hr0 : 0 ≤ Real.sqrt (T' / T) * g := mul_nonneg (Real.sqrt_nonneg _) hg.le
  have e1 : T' / T * (T * T' / g ^ 2) = (T' / g) ^ 2 := by
    first
      | (field_simp; ring)
      | field_simp
  have h3 : Real.sqrt (T' / T) * q = T' / g := by
    rw [hq, ← Real.sqrt_mul (div_nonneg hT'.le hT.le), e1, Real.sqrt_sq (div_nonneg hT'.le hg.le)]
  have hrq : Real.sqrt (T' / T) * g * q = T' := by
    calc Real.sqrt (T' / T) * g * q = (Real.sqrt (T' / T) * q) * g := by ring
      _ = T' / g * g := by rw [h3]
      _ = T' := by field_simp
  calc ∏ v, min (T' * s v ^ 2) T' ≤ ∏ v, (T' * s v) :=
        Finset.prod_le_prod (fun v _ => le_min (mul_nonneg hT'.le (sq_nonneg _)) hT'.le)
          (fun v _ => hv v)
    _ = T' ^ Fintype.card ι * ∏ v, s v := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ = (Real.sqrt (T' / T) * g * q) ^ Fintype.card ι * ∏ v, s v := by rw [hrq]
    _ = (Real.sqrt (T' / T) * g) ^ Fintype.card ι * (q ^ Fintype.card ι * ∏ v, s v) := by
        rw [mul_pow]; ring
    _ ≤ (Real.sqrt (T' / T) * g) ^ Fintype.card ι * 1 :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 _)
    _ ≤ (4 * Real.sqrt (T' / T) * g) ^ Fintype.card ι := by
        rw [mul_one]
        have h4 : Real.sqrt (T' / T) * g ≤ 4 * Real.sqrt (T' / T) * g := by nlinarith
        first
          | exact pow_le_pow_left hr0 h4 _
          | exact pow_le_pow_left₀ hr0 h4 _
end Formalism.MainNotions.BridgeLemma₂
