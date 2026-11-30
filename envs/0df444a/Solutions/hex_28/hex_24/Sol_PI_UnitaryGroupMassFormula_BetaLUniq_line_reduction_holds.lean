-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.line_reduction_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:14.701918+00:00
-- url     : https://prove2.me/submissions/b863c772-ec85-4713-9d62-243994681dfd

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
import Theorems.hex_71.hex_ad.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_hT_comm
import Theorems.hex_a3.hex_22.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_orth_anti
import Theorems.hex_69.hex_63.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_mem_orth_sup
import Theorems.hex_30.hex_61.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_mem_orth_span_singleton
import Theorems.hex_d7.hex_28.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_Xsp_le_orth
import Theorems.hex_6d.hex_ee.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_z_mem_orth
import Theorems.hex_04.hex_c8.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_finrank_Xsp
import Theorems.hex_a9.hex_5f.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_Xflag_r
import Theorems.hex_8f.hex_f0.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_finrank_sup_span
import Theorems.hex_c6.hex_ed.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_isom_apply
import Theorems.hex_19.hex_fc.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_isom_symm_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_6d.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE__257d80014878
import Theorems.hex_1b.hex_bc.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_orth_add
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open LR
namespace PI.UnitaryGroupMassFormula.BetaLUniq
theorem _root_.solution : LineReduce' := by
  intro E _ _ _ S Λ r T T' F F' F'' β₁ β₂ k hdim hΛ hL hU hW h1 h2 hf1 hf2 hz1 hz2 hH hE
  set X' := Xsp F' with hX'def
  set z' := F'.fl.z with hz'def
  set U := UUE Λ F F' with hUdef
  set H := Hp Λ F F' with hHdef
  have hHU : H = orth S U := rfl

  have hzU : z' ∈ U := by
    have : F'.zt ∈ UU Λ F F' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [hL.2] at this
    exact Submodule.subset_span this
  have hXU : X' ≤ U := Xsp_le_UUE' S Λ hΛ F F'
  have hX'r : finrank E X' = r := finrank_Xsp F'
  have hHdim : finrank E H + finrank E U = finrank E S.V := finrank_orth_add S U
  have hX'o : finrank E (orth S X') + finrank E X' = finrank E S.V := finrank_orth_add S X'
  have hHinf : H ⊓ U = ⊥ := by rw [inf_comm, hHU]; exact hU.2

  have hzX : z' ∉ X' := by
    intro hz
    set B : Submodule E S.V := Xsp F ⊔ Submodule.span E {F.zt} ⊔ X'
    have hUU : UU Λ F F' ≤ toO S B := by
      unfold UU
      refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
      · intro x hx
        rw [XLam, Submodule.mem_inf] at hx
        exact (Submodule.mem_sup_left (Submodule.mem_sup_left hx.2) : x ∈ B)
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) : F.zt ∈ B)
      · intro x hx
        rw [XLam, Submodule.mem_inf] at hx
        exact (Submodule.mem_sup_right hx.2 : x ∈ B)
      · rw [Submodule.span_le, Set.singleton_subset_iff, hL.2]
        exact (Submodule.mem_sup_right hz : z' ∈ B)
    have hUB : U ≤ B := by
      show Submodule.span E (UU Λ F F' : Set S.V) ≤ B
      rw [Submodule.span_le]
      intro x hx
      exact hUU hx
    have hB1 : finrank E B ≤ finrank E (Xsp F ⊔ Submodule.span E {F.zt} : Submodule E S.V) + finrank E X' :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have hB2 := Submodule.finrank_add_le_finrank_add_finrank (Xsp F) (Submodule.span E {F.zt})
    have hB3 : finrank E (Submodule.span E {F.zt}) ≤ 1 :=
      (finrank_span_le_card ({F.zt} : Set S.V)).trans (by simp)
    have hB4 := Submodule.finrank_mono hUB
    have hXr := finrank_Xsp F
    have := hU.1
    omega

  set Xp := Xplus F' with hXpdef
  have hXp : Xp = X' ⊔ Submodule.span E {z'} := rfl
  have hXpr : finrank E Xp = r + 1 := by rw [hXp, finrank_sup_span hzX, hX'r]
  have hXpU : Xp ≤ U := sup_le hXU ((Submodule.span_singleton_le_iff_mem _ _).mpr hzU)
  set A := H ⊔ Xp with hAdef
  have hAr : finrank E A = finrank E H + (r + 1) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq H Xp
    have hb : H ⊓ Xp = ⊥ := eq_bot_iff.mpr (hHinf ▸ inf_le_inf_left H hXpU)
    rw [hb, finrank_bot, hXpr] at this
    omega
  have hAo : finrank E (orth S A) + finrank E A = finrank E S.V := finrank_orth_add S A
  have hXA : X' ≤ A := le_sup_left.trans le_sup_right

  have hUH : ∀ u ∈ U, ∀ h ∈ H, S.hT h u = 0 := by
    intro u hu h hh
    rw [hHU, mem_orth] at hh
    exact hT_comm.mp (hh u hu)
  have hXorth : ∀ x ∈ X', x ∈ orth S X' := fun x hx => Xsp_le_orth F' hx
  have hzorth : z' ∈ orth S X' := z_mem_orth F'
  have hXinA : ∀ x ∈ X', x ∈ orth S A := by
    intro x hx
    rw [hAdef, mem_orth_sup, hXp, mem_orth_sup, mem_orth_span_singleton, mem_orth]
    refine ⟨fun h hh => hUH x (hXU hx) h hh, hXorth x hx, ?_⟩
    rw [mem_orth] at hzorth
    exact hT_comm.mp (hzorth x hx)

  obtain ⟨v, hv, hvX⟩ : ∃ v ∈ orth S A, v ∉ X' := by
    refine SetLike.not_le_iff_exists.mp fun h => ?_
    have := Submodule.finrank_mono h
    omega
  have hvXp : v ∈ orth S Xp := orth_anti le_sup_right hv
  have hvH : v ∈ orth S H := orth_anti le_sup_left hv
  have hvX' : v ∈ orth S X' := orth_anti hXA hv
  have hvA : v ∉ A := by
    intro h
    have hvv : S.hT v v = 0 := (mem_orth S).mp hv v h
    exact hvX (hW v hvXp hvv)

  have hAv : orth S X' = A ⊔ Submodule.span E {v} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · refine sup_le (sup_le ?_ (sup_le ?_ ?_)) ?_
      · exact orth_anti hXU
      · exact fun x hx => hXorth x hx
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hzorth
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hvX'
    · rw [finrank_sup_span hvA]
      omega

  have hAo' : orth S A = X' ⊔ Submodule.span E {v} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le (fun x hx => hXinA x hx) ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    · rw [finrank_sup_span hvX]
      omega

  have hX'' : Xsp F'' = X'.map (β₁ : S.V →ₗ[E] S.V) := by
    rw [← Xflag_r F'', ← hf1 r, Xflag_r F']
  have hX''2 : Xsp F'' = X'.map (β₂ : S.V →ₗ[E] S.V) := by
    rw [← Xflag_r F'', ← hf2 r, Xflag_r F']
  have hγX : ∀ x ∈ X', β₁.symm (β₂ x) ∈ X' := by
    intro x hx
    have : β₂ x ∈ Xsp F'' := by rw [hX''2]; exact Submodule.mem_map_of_mem hx
    rw [hX''] at this
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp this
    rw [← hyx]; simpa using hy
  have hγiX : ∀ x ∈ X', β₂.symm (β₁ x) ∈ X' := by
    intro x hx
    have : β₁ x ∈ Xsp F'' := by rw [hX'']; exact Submodule.mem_map_of_mem hx
    rw [hX''2] at this
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp this
    rw [← hyx]; simpa using hy
  have hγ : ∀ x y, S.hT (β₁.symm (β₂ x)) (β₁.symm (β₂ y)) = S.hT x y := by
    intro x y; rw [isom_symm_apply h1, isom_apply h2]
  have hinv : ∀ x, β₁.symm (β₂ (β₂.symm (β₁ x))) = x := by intro x; simp
  have hHW : ∀ h ∈ H, β₁.symm (β₂ h) - h ∈ X' := by
    intro h hh
    have := hH h hh
    rw [hX''] at this
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp this
    have : y = β₁.symm (β₂ h) - h := by
      have := congrArg β₁.symm hyx
      simpa [map_sub] using this
    rw [← this]; exact hy

  set w := β₁.symm (β₂ v) with hwdef
  have hw : w ∈ orth S A := by
    rw [hAdef, mem_orth_sup, hXp, mem_orth_sup, mem_orth_span_singleton, mem_orth, mem_orth]
    refine ⟨?_, ?_, ?_⟩
    · intro h hh
      rw [← hinv h, hγ]
      have key : β₂.symm (β₁ h) = h - β₂.symm (β₁ (β₁.symm (β₂ h) - h)) := by
        simp [map_sub]
      rw [key, map_sub, LinearMap.sub_apply, (mem_orth S).mp hvH h hh,
        (mem_orth S).mp hvX' _ (hγiX _ (hHW h hh)), sub_zero]
    · intro x hx
      rw [← hinv x, hγ]
      exact (mem_orth S).mp hvX' _ (hγiX x hx)
    · have hγz : β₁.symm (β₂ z') = z' := by
        rw [hz2, ← hz1, LinearEquiv.symm_apply_apply]
      rw [← hγz, hγ]
      rw [hXp, mem_orth_sup, mem_orth_span_singleton] at hvXp
      exact hvXp.2
  rw [hAo'] at hw
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hw
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hb
  have hμ : μ = 1 := by
    refine hE v hvXp hvX (fun h hh => (mem_orth S).mp hvH h hh) μ ?_
    rw [← hwdef, ← hab, add_sub_cancel_right]; exact ha
  have hvW : β₁.symm (β₂ v) - v ∈ X' := by
    rw [← hwdef, ← hab, hμ, one_smul, add_sub_cancel_right]; exact ha

  let Wd : Submodule E S.V := X'.comap
    (((β₁.symm : S.V →ₗ[E] S.V) ∘ₗ (β₂ : S.V →ₗ[E] S.V)) - LinearMap.id)
  have hWmem : ∀ x, x ∈ Wd ↔ β₁.symm (β₂ x) - x ∈ X' := by
    intro x; simp [Wd]
  have hle : orth S X' ≤ Wd := by
    rw [hAv]
    refine sup_le (sup_le ?_ (sup_le ?_ ?_)) ?_
    · intro h hh; rw [hWmem]; exact hHW h hh
    · intro x hx; rw [hWmem]; exact X'.sub_mem (hγX x hx) hx
    · rw [Submodule.span_singleton_le_iff_mem, hWmem, hz2, ← hz1, LinearEquiv.symm_apply_apply, sub_self]
      exact X'.zero_mem
    · rw [Submodule.span_singleton_le_iff_mem, hWmem]; exact hvW
  intro x hx
  have hx' := (hWmem x).mp (hle hx)
  rw [hX'']
  refine Submodule.mem_map.mpr ⟨_, hx', ?_⟩
  simp [map_sub]
end PI.UnitaryGroupMassFormula.BetaLUniq
