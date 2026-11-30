-- Prove2me | solution 1 for GlobalTheory.FlagModulus.flag_finrank_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:09.551834+00:00
-- url     : https://prove2.me/submissions/3cbd371d-74e4-40f9-b72e-9855d75e01b9

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
import Theorems.hex_64.hex_ee.Thm_GlobalTheory_FlagModulus_det_eq_of_intertwine
import Theorems.hex_34.hex_69.Thm_GlobalTheory_FlagModulus_det_sup_mul_det_inf
import Theorems.hex_26.hex_87.Thm_GlobalTheory_FlagModulus_mem_homSub
import Theorems.hex_13.hex_3d.Thm_GlobalTheory_FlagModulus_twoSided_apply
import Theorems.hex_ef.hex_04.Thm_GlobalTheory_FlagModulus_twoSided_mulVec
import Theorems.hex_d2.hex_c9.Thm_GlobalTheory_FlagModulus_homSub_stable
import Theorems.hex_68.hex_3f.Thm_GlobalTheory_FlagModulus_detOn_pos
import Theorems.hex_d2.hex_3f.Thm_GlobalTheory_FlagModulus_mem_killing
import Theorems.hex_62.hex_2e.Thm_GlobalTheory_FlagModulus_killing_eq_sup
import Theorems.hex_eb.hex_09.Thm_GlobalTheory_FlagModulus_homSub_eq_inf
import Theorems.hex_e1.hex_86.Thm_GlobalTheory_FlagModulus_telescope_nat
import Theorems.hex_2b.hex_da.Thm_GlobalTheory_FlagModulus_telescope_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_f6.Thm_GlobalTheory_T_det_conj_on_matrices_killing_into_subspace
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}
namespace GlobalTheory.FlagModulus
theorem _root_.solution : ∀ (n : ℕ) (f g : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) (F : ℕ → Submodule ℂ (Fin n → ℂ)) (N : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)), f * g = 1 → ‖f.det‖ = 1 → Monotone F → F 0 = ⊥ → F r = ⊤ → (∀ s, ∀ y ∈ F s, f *ᵥ y ∈ F s) → (∀ X, X ∈ N ↔ ∀ s, s < r → ∀ y ∈ F (s + 1), X *ᵥ y ∈ F s) → Module.finrank ℂ N = ∑ s ∈ Finset.range r, (Module.finrank ℂ (F (s + 1)) - Module.finrank ℂ (F s)) * Module.finrank ℂ (F s) ∧ ∀ φ : N →ₗ[ℂ] N, (∀ X : N, ((φ X : N) : Matrix (Fin n) (Fin n) ℂ) = f * (X : Matrix (Fin n) (Fin n) ℂ) * g) → ‖LinearMap.det φ‖ = ∏ s ∈ Finset.range r, detOn f (F s) ^ Module.finrank ℂ (F (s + 1)) / detOn f (F (s + 1)) ^ Module.finrank ℂ (F s) := by
  intro n f g r F N hfg hdet hF h0 hr hfF hN
  have hgf : g * f = 1 := mul_eq_one_comm.mp hfg
  have hgF : ∀ s, ∀ y ∈ F s, g *ᵥ y ∈ F s := fun s =>
    GlobalTheory.FlagLeviGroup.inv_keeps hgf (F s) (hfF s)
  have hNst : ∀ X ∈ N, twoSided f g X ∈ N := by
    intro X hX
    rw [hN] at hX ⊢
    intro s hs y hy
    rw [twoSided_mulVec]
    exact hfF s _ (hX s hs _ (hgF (s + 1) y hy))
  have hKst : ∀ k, ∀ X ∈ killing N (F k), twoSided f g X ∈ killing N (F k) := by
    intro k X hX
    rw [mem_killing] at hX ⊢
    refine ⟨hNst X hX.1, fun y hy => ?_⟩
    rw [twoSided_mulVec, hX.2 _ (hgF k y hy), Matrix.mulVec_zero]
  have hHst : ∀ P Q : Submodule ℂ (Fin n → ℂ), (∀ y ∈ P, f *ᵥ y ∈ P) → (∀ y ∈ Q, f *ᵥ y ∈ Q) →
      ∀ X ∈ homSub P Q, twoSided f g X ∈ homSub P Q := fun P Q hP hQ =>
    homSub_stable (GlobalTheory.FlagLeviGroup.inv_keeps hgf P hP) hQ
  have key := fun (P Q : Submodule ℂ (Fin n → ℂ)) (hP : ∀ y ∈ P, f *ᵥ y ∈ P)
      (hQ : ∀ y ∈ Q, f *ᵥ y ∈ Q) =>
    GlobalTheory.T.det_conj_on_matrices_killing_into_subspace n f g P Q (homSub P Q) hfg hdet hP hQ (fun _ => mem_homSub)
  have hmono : ∀ k, F k ≤ F (k + 1) := fun k => hF (Nat.le_succ k)
  have hK0 : killing N (F 0) = N := by
    ext X
    rw [mem_killing, h0]
    simp
  have hKr : killing N (F r) = ⊥ := by
    ext X
    rw [mem_killing, hr, Submodule.mem_bot]
    constructor
    · rintro ⟨_, h⟩
      have hX : Matrix.toLin' X = 0 := LinearMap.ext fun y => by
        simpa using h y Submodule.mem_top
      exact (LinearEquiv.map_eq_zero_iff Matrix.toLin').1 hX
    · rintro rfl
      exact ⟨N.zero_mem, fun y _ => Matrix.zero_mulVec y⟩
  have hdim : ∀ k < r, Module.finrank ℂ (killing N (F k)) =
      Module.finrank ℂ (killing N (F (k + 1))) +
        (Module.finrank ℂ (F (k + 1)) - Module.finrank ℂ (F k)) * Module.finrank ℂ (F k) := by
    intro k hk
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (killing N (F (k + 1))) (homSub (F k) (F k))
    rw [← killing_eq_sup hF hN hk, ← homSub_eq_inf hF hN k, (key _ _ (hfF (k + 1)) (hfF k)).1,
      (key _ _ (hfF k) (hfF k)).1] at h1
    have hle1 : Module.finrank ℂ (F k) ≤ Module.finrank ℂ (F (k + 1)) :=
      Submodule.finrank_mono (hmono k)
    have hle2 : Module.finrank ℂ (F (k + 1)) ≤ n := by
      simpa using Submodule.finrank_le (F (k + 1))
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle2
    have E1 : n - Module.finrank ℂ (F (k + 1)) = m := by omega
    have E2 : n - Module.finrank ℂ (F k) = m + e := by omega
    have E3 : Module.finrank ℂ (F (k + 1)) - Module.finrank ℂ (F k) = e := by omega
    rw [E1, E2] at h1
    rw [E3]
    rw [add_mul] at h1
    linarith
  have hstep : ∀ k < r, ‖LinearMap.det ((twoSided f g).restrict (hKst k))‖ =
      ‖LinearMap.det ((twoSided f g).restrict (hKst (k + 1)))‖ *
        (detOn f (F k) ^ Module.finrank ℂ (F (k + 1)) /
          detOn f (F (k + 1)) ^ Module.finrank ℂ (F k)) := by
    intro k hk
    have hm := det_sup_mul_det_inf (twoSided f g) (killing N (F (k + 1))) (homSub (F k) (F k))
      (killing N (F k)) (homSub (F (k + 1)) (F k)) (killing_eq_sup hF hN hk)
      (homSub_eq_inf hF hN k) (hKst (k + 1)) (hHst _ _ (hfF k) (hfF k)) (hKst k)
      (hHst _ _ (hfF (k + 1)) (hfF k))
    have hA := (key _ _ (hfF (k + 1)) (hfF k)).2
      ((twoSided f g).restrict (hHst _ _ (hfF (k + 1)) (hfF k))) (fun X => twoSided_apply f g _)
    have hB := (key _ _ (hfF k) (hfF k)).2
      ((twoSided f g).restrict (hHst _ _ (hfF k) (hfF k))) (fun X => twoSided_apply f g _)
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hm
    simp only [norm_mul] at hnorm
    rw [hA, hB] at hnorm
    have hx := detOn_pos hgf (F k) (hfF k)
    have hy := detOn_pos hgf (F (k + 1)) (hfF (k + 1))
    have hle1 : Module.finrank ℂ (F k) ≤ Module.finrank ℂ (F (k + 1)) :=
      Submodule.finrank_mono (hmono k)
    have hle2 : Module.finrank ℂ (F (k + 1)) ≤ n := by
      simpa using Submodule.finrank_le (F (k + 1))
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle1
    obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le hle2
    have E1 : n - Module.finrank ℂ (F (k + 1)) = m := by omega
    have E2 : n - Module.finrank ℂ (F k) = m + e := by omega
    rw [E1, E2] at hnorm
    rw [he, mul_div_assoc', eq_div_iff (pow_pos hy _).ne']
    apply mul_left_cancel₀ (pow_ne_zero m hx.ne')
    linear_combination hnorm
  have hDr : ‖LinearMap.det ((twoSided f g).restrict (hKst r))‖ = 1 := by
    have hb : ∀ X ∈ (⊥ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)),
        twoSided f g X ∈ (⊥ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
      intro X hX
      rw [Submodule.mem_bot] at hX ⊢
      rw [hX, map_zero]
    have := det_eq_of_intertwine (LinearEquiv.ofEq _ _ hKr) ((twoSided f g).restrict (hKst r))
      ((twoSided f g).restrict hb) (fun x => Subtype.ext rfl)
    rw [← this, LinearMap.det_eq_one_of_subsingleton, norm_one]
  refine ⟨?_, fun φ hφ => ?_⟩
  · have ht := telescope_nat (fun k => Module.finrank ℂ (killing N (F k)))
      (fun s => (Module.finrank ℂ (F (s + 1)) - Module.finrank ℂ (F s)) * Module.finrank ℂ (F s))
      r hdim
    rw [hK0, hKr, finrank_bot, zero_add] at ht
    exact ht
  · have ht := telescope_real (fun k => ‖LinearMap.det ((twoSided f g).restrict (hKst k))‖)
      (fun s => detOn f (F s) ^ Module.finrank ℂ (F (s + 1)) /
        detOn f (F (s + 1)) ^ Module.finrank ℂ (F s)) r hstep
    rw [hDr, one_mul] at ht
    rw [← ht]
    have := det_eq_of_intertwine (LinearEquiv.ofEq _ _ hK0) ((twoSided f g).restrict (hKst 0)) φ
      (fun x => Subtype.ext (by rw [hφ]; exact twoSided_apply f g _))
    rw [this]
end GlobalTheory.FlagModulus
