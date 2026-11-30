-- Prove2me | solution 1 for ConditionalKappaBounds.KapD.kappa_bound_of_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:58.015146+00:00
-- url     : https://prove2.me/submissions/5044d380-1032-4b04-9603-7237289c8df5

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_75.hex_99.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemma
import Definitions.hex_6e.hex_d6.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemmaBridge
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open ConditionalKappaBounds ConditionalKappaBounds.KapD
open Formalism.BasicNotions Formalism.MainNotions
namespace ConditionalKappaBounds.KapD
theorem _root_.solution (hc : DProp) : ∃ C : ℝ, ∀ (D : D7) (L : SizeData₂ D), LiftErrorLocal.ThetaAdjointPositiveScalar D L C := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, fun D L hK j hj => ?_⟩
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hjm : j - 1 < D.R.m := by omega
  have key : ∀ τ : D.what₂.Tau,
      |((((∑ a, D.what₂.kaBig j τ a) - ∑ a, D.what₂.kaSmall j τ a : ℤ)) : ℝ) - ((D.R.k : ℝ) - 1) * wj D j τ| ≤
        C * ((D.R.k : ℝ) * L.Sc + (D.R.m : ℝ) * L.etaSz +
          (D.R.k : ℝ) * (((D.R.k + D.R.m * (D.R.t + 1) : ℕ) : ℝ) + D.R.t)) := by
    intro τ
    have h := hC D.R.k D.R.m D.R.t j D.R.m_add_three_le_k hj1 hj2 (D.hc τ).v (D.hc τ).b
      ((D.hc τ).e ⟨j - 1, hjm⟩) L.Sc L.etaSz (fun i => L.cloud_v τ i) (fun i => L.be_close τ i ⟨j - 1, hjm⟩)
    have hK' := hK j hj1 hj2 τ
    have e1 : (((∑ a, D.what₂.kaBig j τ a : ℤ)) : ℚ) =
        ∑ i : Fin (D.R.k + j - 1), aPlusC D.R.k D.R.m D.R.t j (D.hc τ).v (D.hc τ).b ((D.hc τ).e ⟨j - 1, hjm⟩) i := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hK'.1 i]
      unfold DV.aPlusQ DV.eQ aPlusC
      rw [dif_pos (show 1 ≤ j ∧ j ≤ D.R.m from ⟨hj1, hj2⟩)]
      rfl
    have e2 : (((∑ a, D.what₂.kaSmall j τ a : ℤ)) : ℚ) =
        -∑ c : Fin (D.R.m - j), aMinusC D.R.m D.R.t j (D.hc τ).b ((D.hc τ).e ⟨j - 1, hjm⟩) c := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hK'.2 c]
      unfold DV.aMinusQ DV.eQ aMinusC
      rw [dif_pos (show 1 ≤ j ∧ j ≤ D.R.m from ⟨hj1, hj2⟩)]
    have ew : wj D j τ = (((D.hc τ).e ⟨j - 1, hjm⟩ : ℚ) : ℝ) := by
      unfold wj
      rw [dif_pos hjm]
    have eZ : (((((∑ a, D.what₂.kaBig j τ a) - ∑ a, D.what₂.kaSmall j τ a : ℤ)) : ℝ)) =
        ((((∑ i : Fin (D.R.k + j - 1), aPlusC D.R.k D.R.m D.R.t j (D.hc τ).v (D.hc τ).b ((D.hc τ).e ⟨j - 1, hjm⟩) i) +
          ∑ c : Fin (D.R.m - j), aMinusC D.R.m D.R.t j (D.hc τ).b ((D.hc τ).e ⟨j - 1, hjm⟩) c : ℚ)) : ℝ) := by
      have : ((((∑ a, D.what₂.kaBig j τ a) - ∑ a, D.what₂.kaSmall j τ a : ℤ)) : ℚ) =
          (∑ i : Fin (D.R.k + j - 1), aPlusC D.R.k D.R.m D.R.t j (D.hc τ).v (D.hc τ).b ((D.hc τ).e ⟨j - 1, hjm⟩) i) +
          ∑ c : Fin (D.R.m - j), aMinusC D.R.m D.R.t j (D.hc τ).b ((D.hc τ).e ⟨j - 1, hjm⟩) c := by
        push_cast at e1 e2 ⊢
        rw [e1, e2]; ring
      rw [← this]; push_cast; rfl
    rw [eZ, ew]
    exact h
  have hsum := Finset.abs_sum_le_sum_abs
    (fun τ : D.what₂.Tau => ((((∑ a, D.what₂.kaBig j τ a) - ∑ a, D.what₂.kaSmall j τ a : ℤ)) : ℝ) -
      ((D.R.k : ℝ) - 1) * wj D j τ) Finset.univ
  have hle := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) => key τ)
  rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul] at hle
  unfold LiftErrorLocal.Dpm
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  refine (hsum.trans hle).trans (le_of_eq ?_)
  simp only [Ranks.N]
  push_cast
  ring
end ConditionalKappaBounds.KapD
