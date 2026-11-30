-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.Nset_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:27:06.623148+00:00
-- url     : https://prove2.me/submissions/79e23ff5-000e-4be2-bdb1-9ccdb6d59a35

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Theorems.hex_95.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_flipB_val
import Theorems.hex_b8.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_apply
import Theorems.hex_47.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_mul_apply
import Theorems.hex_d8.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_mem_grpN_iff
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : Nset k r = grpN (levF (levB k r)) (adjH (Hpk k r)) := by
  ext g
  rw [mem_grpN_iff _ _ Hpk_sq]
  constructor
  · rintro ⟨hU, he, hm⟩
    refine ⟨?_, hU⟩

    have hf : ∀ (j : Fin (2 * r + k + 1)) (a : ℕ) (ha : a < r), j.val + a ≤ 2 * r + k →
        g ⟨2 * r + k - a, by omega⟩ j = if (⟨2 * r + k - a, by omega⟩ : Fin (2 * r + k + 1)) = j
          then 1 else 0 := by
      intro j a
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        intro ha hja
        have h1 := congrFun (congrFun hU (eI k r ⟨a, ha⟩)) j
        rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (eI k r ⟨a, ha⟩)] at h1
        · rw [conjTranspose_apply, he ⟨a, ha⟩ _ le_rfl, if_pos rfl, Hpk_mul_apply, Hpk_apply] at h1
          have e1 : flipB k r (eI k r ⟨a, ha⟩) = ⟨2 * r + k - a, by omega⟩ :=
            Fin.ext (by rw [flipB_val]; simp [eI, ha])
          have e2 : sgnB k r (eI k r ⟨a, ha⟩) = 1 := by
            unfold sgnB; rw [if_neg]; simp only [eI]; omega
          rw [e1, e2] at h1
          simpa [eq_comm] using h1
        · intro c _ hc
          rw [conjTranspose_apply]
          by_cases hca : c.val < a
          · have e1 : flipB k r c = ⟨2 * r + k - c.val, by omega⟩ :=
              Fin.ext (by rw [flipB_val, if_pos (Or.inl (by omega))])
            rw [Hpk_mul_apply, e1, ih c.val hca (by omega) (by omega), if_neg, mul_zero, mul_zero]
            intro h; have := congrArg Fin.val h; simp only at this; omega
          · rw [he ⟨a, ha⟩ c (by simp only; omega), if_neg hc, star_zero, zero_mul]
        · simp
    intro a b h
    have hal := a.isLt
    have hbl := b.isLt
    have key : g a b = if a = b then 1 else 0 := by
      unfold levB at h
      by_cases hb : b.val < r
      · have := he ⟨b.val, hb⟩ a (by simp only; split_ifs at h <;> omega)
        exact this
      · by_cases hb2 : b.val ≤ r + k
        · exact hm a b (by omega) hb2 (by split_ifs at h <;> omega)
        · have ha : r + k < a.val ∧ b.val ≤ a.val := by split_ifs at h <;> omega
          have := hf b (2 * r + k - a.val) (by omega) (by omega)
          have e : (⟨2 * r + k - (2 * r + k - a.val), by omega⟩ : Fin (2 * r + k + 1)) = a :=
            Fin.ext (by simp only; omega)
          rwa [e] at this
    rw [Matrix.sub_apply, key, Matrix.one_apply, sub_self]
  · rintro ⟨hF, hU⟩
    have key : ∀ a b, levB k r b ≤ levB k r a → g a b = if a = b then 1 else 0 := fun a b h => by
      have := hF a b (by omega)
      rwa [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply] at this
    refine ⟨hU, fun a i h => key _ _ ?_, fun i j h1 h2 h3 => key _ _ ?_⟩
    · have := a.isLt
      unfold levB eI; simp only; split_ifs <;> omega
    · unfold levB; split_ifs <;> omega
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
