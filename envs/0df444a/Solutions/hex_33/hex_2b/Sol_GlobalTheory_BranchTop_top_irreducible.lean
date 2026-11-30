-- Prove2me | solution 1 for GlobalTheory.BranchTop.top_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:48.010063+00:00
-- url     : https://prove2.me/submissions/c4d40141-4f49-48d9-bc93-c3dd6a60be78

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
import Theorems.hex_22.hex_66.Thm_GlobalTheory_BranchTop_supp_mul
import Theorems.hex_ba.hex_91.Thm_GlobalTheory_BranchTop_supp_sub
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_BranchTop_supp_kc
import Theorems.hex_19.hex_a5.Thm_GlobalTheory_BranchTop_supp_single
import Theorems.hex_a9.hex_f3.Thm_GlobalTheory_BranchTop_low_block
import Theorems.hex_76.hex_24.Thm_GlobalTheory_BranchTop_raise_block
import Theorems.hex_f2.hex_17.Thm_GlobalTheory_BranchTop_levi_block
import Theorems.hex_1f.hex_87.Thm_GlobalTheory_BranchTop_block_tri
import Theorems.hex_23.hex_77.Thm_GlobalTheory_BranchTop_levi_low
import Theorems.hex_ec.hex_cb.Thm_GlobalTheory_BranchTop_low_levi
import Theorems.hex_be.hex_26.Thm_GlobalTheory_BranchTop_raise_low
import Theorems.hex_46.hex_07.Thm_GlobalTheory_BranchTop_low_raise
import Theorems.hex_94.hex_f1.Thm_GlobalTheory_BranchTop_levi_cases
import Theorems.hex_ab.hex_22.Thm_GlobalTheory_BranchTop_mem_of_entries
import Theorems.hex_d9.hex_5f.Thm_GlobalTheory_BranchTop_mem_subQ
import Theorems.hex_5b.hex_89.Thm_GlobalTheory_BranchTop_bracket_step
import Theorems.hex_8b.hex_c4.Thm_GlobalTheory_BranchTop_top_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)
namespace GlobalTheory.BranchTop
theorem _root_.solution : ∀ {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V] {R S : ℕ} (r₀ : Fin R) (s₀ : Fin S)
    (act : ι → Formalism.BasicNotions.TH.Mat R S →ₗ[ℂ] Module.End ℂ V),
    (∀ w X Y, Formalism.BasicNotions.TH.IsKC X → Formalism.BasicNotions.TH.IsKC Y → act w (X * Y - Y * X) = act w X * act w Y - act w Y * act w X) →
    (∀ w w', w ≠ w' → ∀ X Y, Formalism.BasicNotions.TH.IsKC X → Formalism.BasicNotions.TH.IsKC Y → act w X * act w' Y = act w' Y * act w X) →
    ∀ U : Submodule ℂ V, (∀ w X, Formalism.BasicNotions.TH.IsKC X → ∀ v ∈ U, act w X v ∈ U) →
    (∀ N : Submodule ℂ V, N ≤ U → (∀ w X, Formalism.BasicNotions.TH.IsKC X → ∀ v ∈ N, act w X v ∈ N) → N = ⊥ ∨ N = U) →
    ∀ (c c' : ι → ℂ) (T : Submodule ℂ V),
    (∀ v, v ∈ T ↔ v ∈ U ∧ ∀ w, act w (Formalism.BasicNotions.TH.Eab (.inl r₀) (.inl r₀)) v = c w • v ∧
      act w (Formalism.BasicNotions.TH.Eab (.inr s₀) (.inr s₀)) v = c' w • v) →
    (∀ v ∈ T, ∀ w, (∀ i, i ≠ r₀ → act w (Formalism.BasicNotions.TH.Eab (.inl r₀) (.inl i)) v = 0) ∧
      ∀ j, j ≠ s₀ → act w (Formalism.BasicNotions.TH.Eab (.inr s₀) (.inr j)) v = 0) →
    ∀ N : Submodule ℂ V, N ≤ T →
    (∀ w X, Formalism.BasicNotions.TH.IsKC X → (∀ a, X a (.inl r₀) = 0 ∧ X (.inl r₀) a = 0 ∧ X a (.inr s₀) = 0 ∧ X (.inr s₀) a = 0) →
      ∀ v ∈ N, act w X v ∈ N) →
    N = ⊥ ∨ N = T := by
  intro ι V _ _ _ R S r₀ s₀ act hLie hComm U hU hIrr c c' T hTdef hTkill N hNT hk1
  classical
  have hTU : T ≤ U := fun v hv => ((hTdef v).1 hv).1
  have hT : ∀ v ∈ T, ∀ w, act w (Eab (.inl r₀) (.inl r₀)) v = c w • v ∧
      act w (Eab (.inr s₀) (.inr s₀)) v = c' w • v := fun v hv => ((hTdef v).1 hv).2
  let Low : Mat R S → Prop := Supp (lowP r₀ s₀)
  let Levi : Mat R S → Prop := Supp (leviP r₀ s₀)
  let Raise : Mat R S → Prop := Supp (raiseP r₀ s₀)
  have hLowKC : ∀ L, Low L → IsKC L := fun L hL => supp_kc (low_block r₀ s₀) hL
  have hLeviKC : ∀ L, Levi L → IsKC L := fun L hL => supp_kc (levi_block r₀ s₀) hL
  have hRaiseKC : ∀ L, Raise L → IsKC L := fun L hL => supp_kc (raise_block r₀ s₀) hL
  let 𝒮 : Set (Submodule ℂ V) := {P | N ≤ P ∧ ∀ w L, Low L → ∀ v ∈ P, act w L v ∈ P}
  let M : Submodule ℂ V := sInf 𝒮
  have hmin : ∀ P : Submodule ℂ V, N ≤ P → (∀ w L, Low L → ∀ v ∈ P, act w L v ∈ P) → M ≤ P :=
    fun P h1 h2 => sInf_le ⟨h1, h2⟩
  have hNM : N ≤ M := le_sInf fun P hP => hP.1
  have hMlow : ∀ w L, Low L → ∀ v ∈ M, act w L v ∈ M := by
    intro w L hL v hv
    rw [Submodule.mem_sInf] at hv ⊢
    intro P hP
    exact hP.2 w L hL v (hv P hP)

  have hNlevi : ∀ w X, Levi X → ∀ v ∈ N, act w X v ∈ N := by
    intro w X hX v hv
    refine mem_of_entries N (act w) X v fun a b hab => ?_
    have hl : leviP r₀ s₀ a b := by
      by_contra hn; exact hab (hX a b hn)
    rcases levi_cases r₀ s₀ a b hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hsb, h1, h2, h3, h4⟩
    · rw [(hT v (hNT hv) w).1]; exact N.smul_mem _ hv
    · rw [(hT v (hNT hv) w).2]; exact N.smul_mem _ hv
    · refine hk1 w (Eab a b) (supp_kc (P := fun x y => x = a ∧ y = b)
          (by rintro x y ⟨rfl, rfl⟩; exact hsb) (supp_single ⟨rfl, rfl⟩)) (fun d => ?_) v hv
      simp only [Eab, Matrix.single_apply]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

  have hMlevi : ∀ w Y, Levi Y → ∀ v ∈ M, act w Y v ∈ M := by
    have hle : M ≤ subQ act Levi M := by
      refine hmin _ (fun v hv => (mem_subQ act Levi M v).2
        ⟨hNM hv, fun w X hX => hNM (hNlevi w X hX v hv)⟩) ?_
      exact bracket_step act hLie hComm Levi Low Low hLeviKC hLowKC
        (fun X L hX hL => supp_sub (supp_mul (levi_low r₀ s₀) hX hL) (supp_mul (low_levi r₀ s₀) hL hX))
        M hMlow hMlow
    intro w Y hY v hv
    exact ((mem_subQ act Levi M v).1 (hle hv)).2 w Y hY

  have hMraise : ∀ w Y, Raise Y → ∀ v ∈ M, act w Y v ∈ M := by
    have hle : M ≤ subQ act Raise M := by
      refine hmin _ (fun v hv => (mem_subQ act Raise M v).2 ⟨hNM hv, fun w X hX => ?_⟩) ?_
      · refine mem_of_entries M (act w) X v fun a b hab => ?_
        have hr : raiseP r₀ s₀ a b := by
          by_contra hn; exact hab (hX a b hn)
        rcases a with i | j <;> rcases b with k | l <;> simp only [raiseP] at hr
        · obtain ⟨rfl, hk⟩ := hr
          rw [(hTkill v (hNT hv) w).1 k hk]; exact M.zero_mem
        · obtain ⟨rfl, hl⟩ := hr
          rw [(hTkill v (hNT hv) w).2 l hl]; exact M.zero_mem
      · exact bracket_step act hLie hComm Raise Levi Low hRaiseKC hLowKC
          (fun X L hX hL => supp_sub (supp_mul (raise_low r₀ s₀) hX hL)
            (supp_mul (low_raise r₀ s₀) hL hX))
          M hMlow hMlevi
    intro w Y hY v hv
    exact ((mem_subQ act Raise M v).1 (hle hv)).2 w Y hY

  have hMkc : ∀ w X, IsKC X → ∀ v ∈ M, act w X v ∈ M := by
    intro w X hX v hv
    refine mem_of_entries M (act w) X v fun a b hab => ?_
    have hsb : sameBlock a b := by
      by_contra hn; exact hab (hX a b hn)
    rcases block_tri r₀ s₀ a b hsb with h | h | h
    · exact hMlow w _ (supp_single h) v hv
    · exact hMraise w _ (supp_single h) v hv
    · exact hMlevi w _ (supp_single h) v hv
  have hMU : M ≤ U := hmin U (hNT.trans hTU) fun w L hL v hv => hU w L (hLowKC L hL) v hv
  rcases hIrr M hMU hMkc with h0 | hMeq
  · left; exact eq_bot_iff.2 (h0 ▸ hNM)
  · right
    refine le_antisymm hNT ?_
    exact top_step r₀ s₀ act hLie hComm c c' T N M hT hNT hmin (hMeq ▸ hTU)
end GlobalTheory.BranchTop
