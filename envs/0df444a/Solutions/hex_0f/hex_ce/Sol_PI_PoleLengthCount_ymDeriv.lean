-- Prove2me | solution 1 for PI.PoleLengthCount.ymDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:45.255592+00:00
-- url     : https://prove2.me/submissions/b72782bb-55f6-4800-8490-e837773a0c7a

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Theorems.hex_fb.hex_70.Thm_PI_PoleLengthCount_bcol_apply
import Theorems.hex_c6.hex_80.Thm_PI_PoleLengthCount_bcol_sub_single
import Theorems.hex_22.hex_6c.Thm_PI_PoleLengthCount_sum_add_single
import Theorems.hex_a4.hex_89.Thm_PI_PoleLengthCount_eq_sub_add_single
import Theorems.hex_27.hex_a0.Thm_PI_PoleLengthCount_sub_single_of_zero
import Theorems.hex_2f.hex_de.Thm_PI_PoleLengthCount_hasse_single_sfr
import Theorems.hex_27.hex_84.Thm_PI_PoleLengthCount_hasse_sfr_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_40.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_emb
import Theorems.hex_19.hex_d5.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_mul
import Theorems.hex_bf.hex_6f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_7d.Thm_PoleLengthBounds_prod_pow_add_single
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution : PoleLengthBounds.YmDeriv := by
  intro D B P j X ka wL wF G la jj
  suffices H : ∀ (s : ℕ) (γ α : Fin (WeightFamilies.dimY D j) → ℕ), ∑ i, γ i = s → s ≤ ∑ i, α i →
      hasse X la G.w (PoleLengthBounds.bcol jj α) ((PoleLengthBounds.ym G la γ : ↥(Frac0 X la G.w)) : Lw X la G.w) =
        if γ = α then ((PoleLengthBounds.wfr G la jj : ↥(Frac0 X la G.w)) : Lw X la G.w) ^ (∑ i, α i) else 0 from
    fun γ α h => H _ γ α rfl h
  intro s
  induction s with
  | zero =>
    intro γ α hγ _
    have hγ0 : γ = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.1 hγ) i (Finset.mem_univ i)
    subst hγ0
    have hym : PoleLengthBounds.ym G la 0 = 1 := by simp [PoleLengthBounds.ym]
    rw [hym, OneMemClass.coe_one]
    by_cases hα : α = 0
    · subst hα
      have hb : PoleLengthBounds.bcol jj (0 : Fin (WeightFamilies.dimY D j) → ℕ) = 0 := by
        ext ⟨i, k⟩
        rw [bcol_apply]
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [hb, if_pos rfl]
      refine (hasse_zero X la G.w _).trans ?_
      simp
      rfl
    · have hb : PoleLengthBounds.bcol jj α ≠ 0 := by
        intro h
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
        have := congrArg (fun f : Idx D j G.N →₀ ℕ => f (i.succ, jj)) h
        simp only [bcol_apply, Fin.cases_succ, Finsupp.coe_zero, Pi.zero_apply] at this
        exact hi this
      rw [if_neg (Ne.symm hα)]
      have := hasse_emb X la G.w hb 1
      rw [map_one, map_one] at this
      exact this
  | succ s ih =>
    intro γ α hγ hs
    obtain ⟨l, hl⟩ : ∃ l, 1 ≤ γ l := by
      by_contra hc
      push Not at hc
      have : ∑ i, γ i = 0 := Finset.sum_eq_zero fun i _ => by have := hc i; omega
      omega
    obtain ⟨γ', rfl⟩ : ∃ γ' : Fin (WeightFamilies.dimY D j) → ℕ, γ = γ' + Pi.single l 1 := ⟨_, eq_sub_add_single γ l hl⟩
    have hγ's : ∑ i, γ' i = s := by
      have := sum_add_single γ' l
      omega
    have hym : PoleLengthBounds.ym G la (γ' + Pi.single l 1) = sfr X la G.w l.succ * PoleLengthBounds.ym G la γ' :=
      PoleLengthBounds.prod_pow_add_single (fun i => sfr X la G.w i.succ) γ' l
    rw [hym, MulMemClass.coe_mul]
    refine (hasse_mul X la G.w (PoleLengthBounds.bcol jj α) _ _).trans ?_
    have hIHa : hasse X la G.w (PoleLengthBounds.bcol jj α) ((PoleLengthBounds.ym G la γ' : ↥(Frac0 X la G.w)) : Lw X la G.w) = 0 := by
      rw [ih γ' α hγ's (by omega), if_neg]
      · rfl
      · rintro rfl
        omega
    have hsα : s ≤ ∑ i, (α - Pi.single l 1 : Fin (WeightFamilies.dimY D j) → ℕ) i := by
      have h1 : ∑ i, α i ≤ ∑ i, ((α - Pi.single l 1) + Pi.single l 1 : Fin (WeightFamilies.dimY D j) → ℕ) i :=
        Finset.sum_le_sum fun i _ => le_tsub_add
      rw [sum_add_single] at h1
      omega
    have hIHb := ih γ' (α - Pi.single l 1) hγ's hsα
    have tb : hasse X la G.w (Finsupp.single ((l.succ, jj) : Idx D j G.N) 1)
          ((sfr X la G.w l.succ : ↥(Frac0 X la G.w)) : Lw X la G.w) *
        hasse X la G.w (PoleLengthBounds.bcol jj α - Finsupp.single ((l.succ, jj) : Idx D j G.N) 1)
          ((PoleLengthBounds.ym G la γ' : ↥(Frac0 X la G.w)) : Lw X la G.w) =
        if γ' + Pi.single l 1 = α then ((PoleLengthBounds.wfr G la jj : ↥(Frac0 X la G.w)) : Lw X la G.w) ^ (∑ i, α i) else 0 := by
      rw [hasse_single_sfr, bcol_sub_single, hIHb]
      by_cases hγα : γ' + Pi.single l 1 = α
      · have hγ'α : γ' = α - Pi.single l 1 := by
          rw [← hγα]
          funext i
          simp
        rw [if_pos hγ'α, if_pos hγα, ← hγ'α, ← hγα, sum_add_single, pow_succ']
        rfl
      · rw [if_neg hγα, if_neg]
        · exact mul_zero _
        intro h
        apply hγα
        by_cases hal : 1 ≤ α l
        · rw [eq_sub_add_single α l hal, ← h]
        · exfalso
          have hα0 : α l = 0 := by omega
          rw [sub_single_of_zero α l hα0] at h
          subst h
          omega
    have hne : (((0 : Idx D j G.N →₀ ℕ), PoleLengthBounds.bcol jj α) : (Idx D j G.N →₀ ℕ) × (Idx D j G.N →₀ ℕ)) ≠
        (Finsupp.single ((l.succ, jj) : Idx D j G.N) 1,
          PoleLengthBounds.bcol jj α - Finsupp.single ((l.succ, jj) : Idx D j G.N) 1) := fun h =>
      (Finsupp.single_ne_zero.2 one_ne_zero) (congrArg Prod.fst h).symm
    rw [Finset.sum_eq_add _ _ hne]
    · dsimp only
      rw [hIHa, mul_zero, zero_add]
      exact tb
    · rintro ⟨c1, c2⟩ hc ⟨h1, h2⟩
      rw [mem_antidiagonal] at hc
      dsimp only at hc ⊢
      have hc1 : c1 ≠ 0 := by
        rintro rfl
        apply h1
        rw [zero_add] at hc
        rw [hc]
      have hce : c1 ≠ Finsupp.single ((l.succ, jj) : Idx D j G.N) 1 := by
        rintro rfl
        apply h2
        rw [← hc, add_tsub_cancel_left]
      have hle : ∀ p, c1 p ≤ PoleLengthBounds.bcol jj α p := fun p => by
        have := congrArg (fun f : Idx D j G.N →₀ ℕ => f p) hc
        simp only [Finsupp.add_apply] at this
        omega
      rw [hasse_sfr_eq_zero G la jj α l hle hc1 hce, zero_mul]
    · intro h
      exact absurd (mem_antidiagonal.2 (zero_add _)) h
    · intro hnot
      dsimp only
      rw [tb, if_neg]
      · rfl
      intro hγα
      apply hnot
      apply mem_antidiagonal.2
      dsimp only
      refine add_tsub_cancel_of_le (Finsupp.single_le_iff.2 ?_)
      rw [bcol_apply, if_pos rfl, Fin.cases_succ, ← hγα]
      simp
end PI.PoleLengthCount
