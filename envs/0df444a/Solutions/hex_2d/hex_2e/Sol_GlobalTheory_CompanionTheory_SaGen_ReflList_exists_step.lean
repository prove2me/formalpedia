-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.exists_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:53:02.821118+00:00
-- url     : https://prove2.me/submissions/7cad8acd-4dcd-4d94-8af7-5c4a240760cd

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_87.hex_61.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_smul_right
import Theorems.hex_57.hex_c8.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_sub_smul_left
import Theorems.hex_1e.hex_84.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_sub_smul_right
import Theorems.hex_f1.hex_08.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_conj
import Theorems.hex_95.hex_9d.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_isom
import Theorems.hex_ea.hex_e3.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_qr_mulVec
import Theorems.hex_19.hex_b7.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_exists_qrGL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
namespace GlobalTheory.CompanionTheory.SaGen.ReflList
theorem _root_.solution (hc : ∀ x, c (c x) = x) (hN : NormOneGen c) (hJ : ∀ i j, c (Jm j i) = Jm i j)
    (e : Fin M → Fin M → R) (ho : ∀ i j, i ≠ j → hform c Jm (e i) (e j) = 0)
    (hu : ∀ i, IsUnit (hform c Jm (e i) (e i))) (x : GL (Fin M) R) (hx : x ∈ UJ c Jm) (k : Fin M)
    (hfix : ∀ i : Fin M, i < k → (x : Matrix (Fin M) (Fin M) R) *ᵥ e i = e i) :
    ∃ T₂ T₁ : GL (Fin M) R, (T₂ ∈ UJ c Jm ∧ IsQR c Jm (T₂ : Matrix (Fin M) (Fin M) R)) ∧
      (T₁ ∈ UJ c Jm ∧ IsQR c Jm (T₁ : Matrix (Fin M) (Fin M) R)) ∧
      ∀ i : Fin M, i ≤ k → ((T₂ * T₁ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) *ᵥ e i =
        (x : Matrix (Fin M) (Fin M) R) *ᵥ e i := by
  obtain ⟨u, hudef⟩ : ∃ u, u = e k := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f, f = (x : Matrix (Fin M) (Fin M) R) *ᵥ u := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α, α = hform c Jm u u := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = hform c Jm u f := ⟨_, rfl⟩
  have hff : hform c Jm f f = α := by rw [hfdef, hform_isom c Jm hx, hαdef]
  have hαu : IsUnit α := by rw [hαdef, hudef]; exact hu k
  have hcα : c α = α := by rw [hαdef]; exact hform_conj c Jm hc hJ u u
  have hfu : hform c Jm f u = c p := by rw [hpdef]; exact (hform_conj c Jm hc hJ u f).symm
  obtain ⟨μ, hμ, h1, h2⟩ := hN α p hαu hcα
  have hμ' : c μ * μ = 1 := by rw [mul_comm]; exact hμ
  obtain ⟨w, hwdef⟩ : ∃ w, w = u - μ • f := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d, d = hform c Jm w u := ⟨_, rfl⟩
  have hd : d = α - c μ * c p := by
    rw [hddef, hwdef, hform_sub_smul_left, hfu, hαdef]
  have hdu : IsUnit d := by
    have := h1.map c
    rwa [map_sub, map_mul, hcα, ← hd] at this
  have hcd : c d = α - μ * p := by
    rw [hd, map_sub, map_mul, hc, hc, hcα]
  have hww : hform c Jm w w = d + c d := by
    have e1 : hform c Jm w w = hform c Jm u w - c μ * hform c Jm f w := by
      conv_lhs => rw [hwdef]
      rw [hform_sub_smul_left]
      rw [hwdef]
    rw [e1, hwdef, hform_sub_smul_right, hform_sub_smul_right, hff, hfu, ← hαdef, ← hpdef, hcd, hd]
    linear_combination α * hμ'
  have hwwu : IsUnit (hform c Jm w w) := by
    have : hform c Jm w w = 2 * α - μ * p - c (μ * p) := by
      rw [hww, hcd, hd, map_mul]
      ring
    rw [this]
    exact h2
  obtain ⟨di, hdi⟩ := hdu.exists_right_inv
  obtain ⟨αi, hαi⟩ := hαu.exists_right_inv
  have hcdi : c d * c di = 1 := by rw [← map_mul, hdi, map_one]
  obtain ⟨T₁, hT₁, hT₁U, hT₁Q⟩ := exists_qrGL c Jm hc hJ (a := w) (l := -c d * di) (k := -di) hwwu
    (by
      rw [map_mul, map_neg, hc]
      linear_combination (c d * c di) * hdi + hcdi)
    (by
      rw [hww]
      linear_combination (-1 : R) * hdi)
  obtain ⟨T₂, hT₂, hT₂U, hT₂Q⟩ := exists_qrGL c Jm hc hJ (a := f) (l := c μ) (k := (c μ - 1) * αi)
    (by rw [hff]; exact hαu) (by rw [hc]; exact hμ')
    (by
      rw [hff]
      linear_combination (c μ - 1) * hαi)
  have hT₁u : qr c Jm w (-di) *ᵥ u = μ • f := by
    rw [qr_mulVec, ← hddef]
    have e1 : -di * d = -1 := by linear_combination (-1 : R) * hdi
    rw [e1, hwdef]
    simp
  have hT₂μ : qr c Jm f ((c μ - 1) * αi) *ᵥ (μ • f) = f := by
    rw [qr_mulVec, hform_smul_right, hff, ← add_smul]
    have e1 : μ + (c μ - 1) * αi * (μ * α) = 1 := by
      linear_combination ((c μ - 1) * μ) * hαi + hμ'
    rw [e1, one_smul]
  refine ⟨T₂, T₁, ⟨hT₂U, hT₂Q⟩, ⟨hT₁U, hT₁Q⟩, fun i hi => ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, hT₁, hT₂]
  rcases hi.lt_or_eq with hlt | rfl
  · have huo : hform c Jm u (e i) = 0 := by rw [hudef]; exact ho _ _ hlt.ne'
    have hfo : hform c Jm f (e i) = 0 := by
      rw [hfdef, ← hfix i hlt, hform_isom c Jm hx]
      exact huo
    have hwo : hform c Jm w (e i) = 0 := by
      rw [hwdef, hform_sub_smul_left, huo, hfo]
      simp
    have a1 : qr c Jm w (-di) *ᵥ e i = e i := by
      rw [qr_mulVec, hwo, mul_zero, zero_smul, add_zero]
    rw [a1, qr_mulVec, hfo, mul_zero, zero_smul, add_zero, hfix i hlt]
  · rw [← hudef, hT₁u, hT₂μ, hfdef]
end GlobalTheory.CompanionTheory.SaGen.ReflList
