-- Prove2me | solution 1 for GlobalTheory.DegVol.RealMat.inN_of_nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:21.154257+00:00
-- url     : https://prove2.me/submissions/60445727-f225-488f-a0fb-3f3ec0b687b0

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Theorems.hex_12.hex_e7.Thm_GlobalTheory_DegVol_RealMat_herm_eI
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_DegVol_RealMat_herm_smul_right
import Theorems.hex_66.hex_d9.Thm_GlobalTheory_DegVol_RealMat_herm_mulVec
import Theorems.hex_6c.hex_44.Thm_GlobalTheory_DegVol_RealMat_phi_sub
import Theorems.hex_d9.hex_06.Thm_GlobalTheory_DegVol_RealMat_mem_Xa_of_coord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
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
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RealMat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {k r : ℕ} {σ : K →+* ℂ} {Φ : V → Fin (2 * r + k + 1) → ℂ}
variable {F : FlagD H r} {t : Fin r → ℂ}
namespace GlobalTheory.DegVol.RealMat
theorem _root_.solution (h : IsReal H k r σ Φ) (ht : ∀ a, t a ≠ 0)
    (he : ∀ a, Φ (F.e a.castSucc) = t a • bvec (eI k r a)) {s : V ≃ₗ[K] V} {m : Mat k r}
    (hm : ∀ x, m *ᵥ Φ x = Φ (s x)) (hN : m ∈ Nset k r) : F.InN (s : V →ₗ[K] V) := by
  have hc := ((WeylGroupFacts.nset_iff m).1 hN).2
  refine ⟨fun x y => σ.injective ?_, s.bijective, fun a => ?_, fun y hy => ?_⟩
  · rw [← h.2.2.1, ← h.2.2.1, LinearEquiv.coe_coe, ← hm, ← hm, herm_mulVec, show mᴴ * Hpk k r * m = Hpk k r from hN.1]
  · refine mem_Xa_of_coord h ht he a.2.le fun i hi => ?_
    rw [phi_sub h, LinearEquiv.coe_coe, ← hm, he, mulVec_smul, ← smul_sub, Pi.smul_apply, Pi.sub_apply]
    have := hN.2.1 a i hi
    simp [bvec, Pi.single_apply, this]
  · refine mem_Xa_of_coord h ht he le_rfl fun i hi => ?_
    have hz : ∀ j : Fin (2 * r + k + 1), r + k < j.val → Φ y j = 0 := fun j hj => by
      have hj2 := j.2
      let a : Fin r := ⟨2 * r + k - j.val, by omega⟩
      have e : esI k r a = j := Fin.ext (by simp only [esI, a]; omega)
      have h0 : H.B y (F.e a.castSucc) = 0 := by rw [← H.herm, hy, star_zero]
      have := h.2.2.1 y (F.e a.castSucc)
      rw [h0, map_zero, he, herm_smul_right, herm_eI, e, mul_eq_zero, star_eq_zero, or_iff_right (ht a)] at this
      exact this
    rw [phi_sub h, LinearEquiv.coe_coe, ← hm, Pi.sub_apply, sub_eq_zero, mulVec, dotProduct, Finset.sum_eq_single i]
    · by_cases hi2 : i.val ≤ r + k
      · rw [hc i i hi2 (Or.inr hi), if_pos rfl, one_mul]
      · rw [hz i (by omega), mul_zero]
    · intro j _ hj
      by_cases hj2 : j.val ≤ r + k
      · rw [hc i j hj2 (Or.inr hi), if_neg hj.symm, zero_mul]
      · rw [hz j (by omega), mul_zero]
    · simp
end GlobalTheory.DegVol.RealMat
