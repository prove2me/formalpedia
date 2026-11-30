-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.signature_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:45.831654+00:00
-- url     : https://prove2.me/submissions/515addbf-06d8-4650-987b-2af7c32f5660

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_6f.hex_77.Thm_GlobalTheory_RealPlaceCompare_decompose
import Theorems.hex_87.hex_49.Thm_GlobalTheory_RealPlaceCompare_qf_add_smul
import Theorems.hex_a9.hex_8f.Thm_GlobalTheory_RealPlaceCompare_finrank_le_of_pos
import Theorems.hex_44.hex_cd.Thm_GlobalTheory_RealPlaceCompare_finrank_le_of_neg
import Theorems.hex_f9.hex_97.Thm_GlobalTheory_RealPlaceCompare_eq_zero_of_sum_normSq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_96.hex_77.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ActionCoordinates_herm_self
import Theorems.hex_0f.hex_96.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PerpendicularEmbedding_herm_self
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
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution {x₀ : PerpendicularEmbedding.Sp P Q}
    {A : Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ} {j : UpqT P' Q' → UpqT P Q}
    (h : PerpendicularEmbedding.IsPerpEmb x₀ A j) :
    (PerpendicularEmbedding.qf x₀ = 1 → P = P' + 1 ∧ Q = Q') ∧ (PerpendicularEmbedding.qf x₀ = -1 → P = P' ∧ Q = Q' + 1) := by
  let T : (PerpendicularEmbedding.Sp P' Q' × ℂ) →ₗ[ℂ] PerpendicularEmbedding.Sp P Q :=
    (Matrix.toLin' A).coprod (LinearMap.toSpanSingleton ℂ _ x₀)
  have hq : ∀ u, PerpendicularEmbedding.qf (A *ᵥ u) = PerpendicularEmbedding.qf u := fun u => by
    have := h.1 u u
    rw [PerpendicularEmbedding.herm_self, PerpendicularEmbedding.herm_self] at this
    exact_mod_cast this
  have hT : ∀ u a, PerpendicularEmbedding.qf (T (u, a)) = PerpendicularEmbedding.qf u + Complex.normSq a * PerpendicularEmbedding.qf x₀ :=
    fun u a => by
      rw [← hq u]; exact qf_add_smul ((h.2.1 _).2 ⟨u, rfl⟩) a
  have hdim : PerpendicularEmbedding.qf x₀ ≠ 0 → P + Q ≤ P' + Q' + 1 := fun h0 => by
    have := LinearMap.finrank_le_finrank_of_surjective (f := T) fun y => by
      obtain ⟨u, a, hu⟩ := decompose h0 h y
      exact ⟨(u, a), hu⟩
    simpa using this
  have l : ∀ u, PerpendicularEmbedding.qf (inlMap P' Q' u) = ∑ i, Complex.normSq (u i) := fun u => by
    simp [PerpendicularEmbedding.qf, inlMap]
  have r : ∀ u, PerpendicularEmbedding.qf (inrMap P' Q' u) = -∑ i, Complex.normSq (u i) := fun u => by
    simp [PerpendicularEmbedding.qf, inrMap]
  have hP : P' ≤ P := by
    simpa using finrank_le_of_pos ((Matrix.toLin' A).comp (inlMap P' Q')) fun u hu =>
      eq_zero_of_sum_normSq (by rw [← l, ← hq]; exact hu)
  have hQ : Q' ≤ Q := by
    simpa using finrank_le_of_neg ((Matrix.toLin' A).comp (inrMap P' Q')) fun u hu =>
      eq_zero_of_sum_normSq (by rw [← neg_nonneg, ← r, ← hq]; exact hu)
  constructor
  · intro h1
    have h2 := hdim (by rw [h1]; exact one_ne_zero)
    have h3 : P' + 1 ≤ P := by
      simpa using finrank_le_of_pos (T.comp ((inlMap P' Q').prodMap LinearMap.id)) fun v hv => by
        have h4 : PerpendicularEmbedding.qf (T (inlMap P' Q' v.1, v.2)) ≤ 0 := hv
        rw [hT, l, h1, mul_one] at h4
        have h5 := Complex.normSq_nonneg v.2
        have h6 : 0 ≤ ∑ i, Complex.normSq (v.1 i) :=
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        exact Prod.ext (eq_zero_of_sum_normSq (by linarith))
          (Complex.normSq_eq_zero.1 (by linarith))
    omega
  · intro h1
    have h2 := hdim (by rw [h1]; norm_num)
    have h3 : Q' + 1 ≤ Q := by
      simpa using finrank_le_of_neg (T.comp ((inrMap P' Q').prodMap LinearMap.id)) fun v hv => by
        have h4 : 0 ≤ PerpendicularEmbedding.qf (T (inrMap P' Q' v.1, v.2)) := hv
        rw [hT, r, h1] at h4
        have h5 := Complex.normSq_nonneg v.2
        have h6 : 0 ≤ ∑ i, Complex.normSq (v.1 i) :=
          Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        exact Prod.ext (eq_zero_of_sum_normSq (by linarith))
          (Complex.normSq_eq_zero.1 (by linarith))
    omega
end GlobalTheory.RealPlaceCompare
