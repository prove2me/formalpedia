-- Prove2me | solution 1 for GlobalTheory.TensorHW.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:54:54.713851+00:00
-- url     : https://prove2.me/submissions/ca4a248e-34fc-463f-8f99-42db31245462

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_00.hex_86.Thm_GlobalTheory_TensorHW_same_refl
import Theorems.hex_34.hex_0f.Thm_P2M_GlobalTheory_TensorHW_same_of_pos__e566b5a37044
import Theorems.hex_98.hex_16.Thm_GlobalTheory_TensorHW_eig_shift
import Theorems.hex_a4.hex_6b.Thm_GlobalTheory_TensorHW_mem_hw
import Theorems.hex_93.hex_3b.Thm_GlobalTheory_TensorHW_gen_top
import Theorems.hex_ad.hex_27.Thm_GlobalTheory_TensorHW_grad_lt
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.TensorHW
theorem _root_.solution {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct act) {μ : Ix p q → ℚ} {v : V}
    (hv : IsHW act μ v) (hirr : ∀ W, KStable act W → W = ⊥ ∨ W = ⊤) :
    ∃ φ : V →ₗ[ℂ] ℂ, φ v ≠ 0 ∧ (∀ a y, φ (act (Eab a a) y) = ((μ a : ℚ) : ℂ) * φ y) ∧
      ∀ a b, posC a b → ∀ y, φ (act (Eab b a) y) = 0 := by
  have hgen := gen_top hL hv hirr
  obtain ⟨hv0, hv⟩ := hv
  rw [mem_hw] at hv
  set c : Ix p q → ℂ := fun a => (grad p q a : ℂ) with hc
  set h : Module.End ℂ V := act (Matrix.diagonal c) with hh
  set m : ℂ := ∑ a, c a * ((μ a : ℚ) : ℂ) with hm
  have hvm : v ∈ h.eigenspace m := by
    rw [Module.End.mem_eigenspace_iff]
    have : (Matrix.diagonal c : Mat p q) = ∑ a, c a • Eab a a := by
      ext i j
      simp only [Matrix.sum_apply, Eab, Matrix.smul_apply, Matrix.single_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hh, this, hm]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hv.1, Finset.sum_smul,
      mul_smul]
  set Q : Submodule ℂ V := ⨆ (t : ℂ) (_ : t.re < m.re), h.eigenspace t with hQ
  have hvQ : v ∉ Q := by
    intro hvQ
    have hd := Module.End.eigenspaces_iSupIndep h m
    have hle : Q ≤ ⨆ (j : ℂ) (_ : j ≠ m), h.eigenspace j := by
      refine iSup₂_le fun t ht => le_iSup₂_of_le t ?_ le_rfl
      rintro rfl
      exact lt_irrefl _ ht
    exact hv0 (Submodule.disjoint_def.1 hd v hvm (hle hvQ))
  have hshift : ∀ a b, sameBlock a b → ∀ t : ℂ, (t + (c a - c b)).re < m.re →
      ∀ y ∈ h.eigenspace t, act (Eab a b) y ∈ Q := by
    intro a b hab t ht y hy
    exact (le_iSup₂_of_le (f := fun (t : ℂ) (_ : t.re < m.re) => h.eigenspace t) _ ht le_rfl :
      _ ≤ Q) (eig_shift hL c hab hy)
  have hQst : ∀ a b, sameBlock a b → grad p q a ≤ grad p q b → ∀ y ∈ Q, act (Eab a b) y ∈ Q := by
    intro a b hab hle
    have : Q ≤ Q.comap (act (Eab a b)) := by
      refine iSup₂_le fun t ht y hy => hshift a b hab t ?_ y hy
      simp only [hc, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      linarith
    exact this
  have hvlow : ∀ a b, posC a b → act (Eab b a) v ∈ Q := by
    intro a b hab
    refine hshift b a (same_of_pos' hab) m ?_ v hvm
    simp only [hc, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith [grad_lt hab]
  have hlow : ∀ a b, posC a b → ∀ y ∈ (ℂ ∙ v) ⊔ Q, act (Eab b a) y ∈ Q := by
    intro a b hab
    have : (ℂ ∙ v) ⊔ Q ≤ Q.comap (act (Eab b a)) := by
      refine sup_le ?_ (hQst b a (same_of_pos' hab) (grad_lt hab).le)
      rw [Submodule.span_singleton_le_iff_mem]
      exact hvlow a b hab
    exact this
  have htop : (ℂ ∙ v) ⊔ Q = ⊤ :=
    hgen _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
      fun a b hab y hy => Submodule.mem_sup_right (hlow a b hab y hy)
  obtain ⟨φ, hφv, hφQ⟩ := Submodule.exists_le_ker_of_notMem hvQ
  refine ⟨φ, hφv, fun a y => ?_, fun a b hab y => hφQ (hlow a b hab y (htop ▸ Submodule.mem_top))⟩
  have hy : y ∈ (ℂ ∙ v) ⊔ Q := htop ▸ Submodule.mem_top
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h1 : φ z = 0 := hφQ hz
  have h2 : φ (act (Eab a a) z) = 0 := hφQ (hQst a a (same_refl a) le_rfl z hz)
  simp only [map_add, map_smul, hv.1, h1, h2, smul_eq_mul]
  ring
end GlobalTheory.TensorHW
