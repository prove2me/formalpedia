-- Prove2me | Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:07:59.09741+00:00
-- url     : https://prove2.me/theorems/28335d3a-0ba2-5662-8d7d-1a59464309bc
-- title:
--   Frame Dual Unipotent Group Acts Unitriangular Onto
-- statement:
--   Definitions and structural lemmas for Frame Dual Unipotent Group Acts Unitriangular Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
def lf (w : V) : V →ₗ[E] E where
  toFun y := H.h y w
  map_add' x y := H.h_add_left x y w
  map_smul' a x := by simp [H.h_smul_left]
lemma h_right (x y : V) : H.h x y = M.L.cj (H.h y x) := H.h_herm y x
lemma h_sub_left (x x' y : V) : H.h (x - x') y = H.h x y - H.h x' y := (lf H y).map_sub x x'
lemma h_neg_left (x y : V) : H.h (-x) y = -H.h x y := (lf H y).map_neg x
lemma h_neg_right (x y : V) : H.h x (-y) = -H.h x y := by
  rw [h_right H x, h_neg_left, map_neg, ← h_right]
def eichF (x v : V) (c : F) (y : V) : V :=
  y + H.h y v • x - H.h y x • v + (algebraMap F E c * H.h y x) • x
def eichL (x v : V) (c : F) : V →ₗ[E] V where
  toFun := eichF H x v c
  map_add' y y' := by
    simp only [eichF, H.h_add_left, add_smul, mul_add]; abel
  map_smul' a y := by
    simp only [eichF, H.h_smul_left, RingHom.id_apply]; module
lemma eich_hL (x v : V) (c : F) (y w : V) : H.h (eichF H x v c y) w =
    H.h y w + H.h y v * H.h x w - H.h y x * H.h v w + algebraMap F E c * H.h y x * H.h x w := by
  simp only [eichF, H.h_add_left, h_sub_left, H.h_smul_left]
section Eich
variable {x v : V} {c : F}
lemma eich_inv (hxx : H.h x x = 0) (hxv : H.h x v = 0)
    (hc : 2 * algebraMap F E c + H.h v v = 0) (y : V) :
    eichF H x v c (eichF H (-x) v c y) = y := by
  have hvx : H.h v x = 0 := by rw [h_right, hxv, map_zero]
  have e1 : H.h (eichF H (-x) v c y) v = H.h y v + H.h y x * H.h v v := by
    rw [eich_hL, h_neg_left, h_neg_right, hxv]; ring
  have e2 : H.h (eichF H (-x) v c y) x = H.h y x := by
    rw [eich_hL, h_neg_left, h_neg_right, hxx, hvx]; ring
  have key : eichF H x v c (eichF H (-x) v c y) - y =
      ((2 * algebraMap F E c + H.h v v) * H.h y x) • x := by
    unfold eichF at e1 e2 ⊢
    rw [e1, e2, h_neg_right]
    module
  rw [hc, zero_mul, zero_smul, sub_eq_zero] at key
  exact key
def eichE (hxx : H.h x x = 0) (hxv : H.h x v = 0) (hc : 2 * algebraMap F E c + H.h v v = 0) :
    V ≃ₗ[E] V :=
  LinearEquiv.ofLinear (eichL H x v c) (eichL H (-x) v c)
    (LinearMap.ext fun y => eich_inv H hxx hxv hc y)
    (LinearMap.ext fun y => by
      have h1 : H.h (-x) (-x) = 0 := by rw [h_neg_left, h_neg_right, neg_neg, hxx]
      have h2 : H.h (-x) v = 0 := by rw [h_neg_left, hxv, neg_zero]
      have := eich_inv H h1 h2 hc y
      rw [neg_neg] at this
      exact this)
end Eich
lemma flag_iff {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (A : ℕ → Submodule R W)
    (h0 : A 0 = ⊥) (hm : ∀ j, A j ≤ A (j + 1)) (r : ℕ) (g : W ≃ₗ[R] W)
    (hg : ∀ j, j < r → ∀ v ∈ A (j + 1), g v - v ∈ A j) :
    ∀ j, j ≤ r → ∀ v, g v ∈ A j ↔ v ∈ A j := by
  have hs : ∀ j, j ≤ r → ∀ w ∈ A j, ∃ v ∈ A j, g v = w := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      rw [h0] at hw ⊢
      exact ⟨0, by simp, by simpa using hw.symm⟩
    | succ j ih =>
      intro hj w hw
      obtain ⟨u, hu, hgu⟩ := ih (by omega) _ (hg j (by omega) w hw)
      refine ⟨w - u, (A (j + 1)).sub_mem hw (hm j hu), ?_⟩
      rw [map_sub, hgu]; abel
  intro j hj v
  constructor
  · intro h
    obtain ⟨u, hu, hgu⟩ := hs j hj _ h
    rwa [← g.injective hgu]
  · intro h
    cases j with
    | zero =>
      rw [h0] at h ⊢
      simpa using h
    | succ j =>
      have h1 := (A (j + 1)).add_mem (hm j (hg j (by omega) v h)) h
      simpa using h1
section Frame
variable {H} {r : ℕ} (Fr : FrameD H r)
lemma Fj_zero : Fr.Fj 0 = ⊥ := by simp [FrameD.Fj]
lemma Fj_mono {j j' : ℕ} (h : j ≤ j') : Fr.Fj j ≤ Fr.Fj j' :=
  Submodule.span_mono (Set.image_mono fun i (hi : (i : ℕ) < j) => (show (i : ℕ) < j' by omega))
lemma Fj_r : Fr.Fj r = H.X Fr.f := by
  unfold FrameD.Fj HermSp.X
  congr 1
  ext x
  simp [FrameD.e]
lemma span_fin_eq (a : Fin r) :
    Submodule.span E ((fun b : Fin r => Fr.f b.castSucc) '' {b | b < a}) = Fr.Fj a.val := rfl
lemma perp_gen (y : V) (h : ∀ a : Fin r, H.h (Fr.f a.castSucc) y = 0) :
    ∀ w ∈ H.X Fr.f, H.h w y = 0 := by
  have : H.X Fr.f ≤ LinearMap.ker (lf H y) :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact h a)
  exact fun w hw => this hw
lemma X_iso : ∀ w ∈ H.X Fr.f, ∀ w' ∈ H.X Fr.f, H.h w w' = 0 := by
  intro w hw w' hw'
  refine perp_gen Fr w' (fun a => ?_) w hw
  rw [h_right, perp_gen Fr _ (fun b => Fr.h_iso _ _ (Or.inl (Fin.castSucc_ne_last b))) w' hw', map_zero]
end Frame
section NUgrp
variable {H} {r : ℕ} (Fr : FrameD H r)
lemma NU_step {g : V ≃ₗ[E] V} (hg : g ∈ NU H Fr.f) :
    ∀ j, j < r → ∀ v ∈ Fr.Fj (j + 1), g v - v ∈ Fr.Fj j := by
  intro j hj
  have : Fr.Fj (j + 1) ≤ (Fr.Fj j).comap ((g : V →ₗ[E] V) - LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have h2 := hg.2.1 a
    rw [span_fin_eq] at h2
    have ha' : a.val < j + 1 := ha
    show g (Fr.f a.castSucc) - Fr.f a.castSucc ∈ Fr.Fj j
    exact Fj_mono Fr (by omega) h2
  intro v hv
  exact this hv
lemma NU_flag {g : V ≃ₗ[E] V} (hg : g ∈ NU H Fr.f) : ∀ j, j ≤ r → ∀ v, g v ∈ Fr.Fj j ↔ v ∈ Fr.Fj j :=
  flag_iff Fr.Fj (Fj_zero Fr) (fun j => Fj_mono Fr (Nat.le_succ j)) r g (NU_step Fr hg)
def NUg : Subgroup (V ≃ₗ[E] V) where
  carrier := NU H Fr.f
  one_mem' := ⟨fun x y => rfl, fun a => by simp, fun v _ => by simp⟩
  mul_mem' := by
    intro g k hg hk
    refine ⟨fun x y => by simp [hg.1 _ _, hk.1 x y], fun a => ?_, fun v hv => ?_⟩
    · have hga := hg.2.1 a
      have hka := hk.2.1 a
      rw [span_fin_eq] at hga hka ⊢
      have h1 : g (k (Fr.f a.castSucc) - Fr.f a.castSucc) ∈ Fr.Fj a.val :=
        (NU_flag Fr hg a.val a.isLt.le _).2 hka
      have : (g * k) (Fr.f a.castSucc) - Fr.f a.castSucc =
          g (k (Fr.f a.castSucc) - Fr.f a.castSucc) + (g (Fr.f a.castSucc) - Fr.f a.castSucc) := by
        rw [map_sub]; simp
      rw [this]; exact add_mem h1 hga
    · have hk3 := hk.2.2 v hv
      have hg3 := hg.2.2 v hv
      rw [← Fj_r] at hk3 hg3 ⊢
      have h1 : g (k v - v) ∈ Fr.Fj r := (NU_flag Fr hg r le_rfl _).2 hk3
      have : (g * k) v - v = g (k v - v) + (g v - v) := by rw [map_sub]; simp
      rw [this]; exact add_mem h1 hg3
  inv_mem' := by
    intro g hg
    refine ⟨fun x y => ?_, fun a => ?_, fun v hv => ?_⟩
    · have := hg.1 (g⁻¹ x) (g⁻¹ y)
      simp only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at this ⊢
      exact this.symm
    · have hga := hg.2.1 a
      rw [span_fin_eq] at hga ⊢
      refine (NU_flag Fr hg a.val a.isLt.le _).1 ?_
      have : g (g⁻¹ (Fr.f a.castSucc) - Fr.f a.castSucc) = -(g (Fr.f a.castSucc) - Fr.f a.castSucc) := by
        rw [map_sub]; simp
      rw [this]; exact neg_mem hga
    · have hg3 := hg.2.2 v hv
      rw [← Fj_r] at hg3 ⊢
      refine (NU_flag Fr hg r le_rfl _).1 ?_
      have : g (g⁻¹ v - v) = -(g v - v) := by rw [map_sub]; simp
      rw [this]; exact neg_mem hg3
end NUgrp
section Tri
variable {H} {r : ℕ} (Fr : FrameD H r)
end Tri
section Onto
variable {H} {r : ℕ} (Fr : FrameD H r)
end Onto
section Final
variable {H} {r : ℕ} (Fr : FrameD H r)
end Final
end GlobalTheory.LocOver.UnipOnto
namespace GlobalTheory.LocOver.UnipOnto
end GlobalTheory.LocOver.UnipOnto


