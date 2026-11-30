-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.exists_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:00.95298+00:00
-- url     : https://prove2.me/submissions/b55ac61f-a20a-40aa-8ed8-fb09d0823ff0

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_c3.hex_68.Thm_GlobalTheory_SnMass_RootUniq_blockIdx_mono
import Theorems.hex_4a.hex_e7.Thm_GlobalTheory_SnMass_RootUniq_mem_rootPat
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
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {r : ℕ} (p : Point ℂ (r + 1)) {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hu : Up u) (hv : Up v) :
    ∃ T : (rootPat p → ℂ) → (rootPat p → ℂ), MeasurePreserving T volume volume ∧
      ∀ X, Up X → (fun q : rootPat p => (u * X * v) q.1.1 q.1.2) = T fun q => X q.1.1 q.1.2 := by
  let M : Matrix (rootPat p) (rootPat p) ℂ := fun q q' => u q.1.1 q'.1.1 * v q'.1.2 q.1.2
  have hdet : M.det = 1 := by
    let key : rootPat p → ℕ ×ₗ ℕ := fun q => toLex (q.1.1.val, r + 1 - q.1.2.val)
    have hk : Function.Injective key := by
      intro a b hab
      have := toLex.injective hab
      simp only [Prod.mk.injEq] at this
      have h1 := a.1.2.2
      have h2 := b.1.2.2
      exact Subtype.ext (Prod.ext (Fin.ext this.1) (Fin.ext (by omega)))
    rw [@Matrix.det_of_isUpperTriangular _ _ M _ _ _ (LinearOrder.lift' key hk) ?_]
    · exact Finset.prod_eq_one fun q _ => by simp only [M, hu.2, hv.2, mul_one]
    · intro i j hij
      have hij' : key j < key i := hij
      rcases Prod.Lex.toLex_lt_toLex.1 hij' with h | h
      · simp only [M]
        rw [hu.1 _ _ (Fin.lt_def.2 h), zero_mul]
      · simp only [M]
        rw [hv.1 _ _ (Fin.lt_def.2 (by have := h.2; simp only at this; omega)), mul_zero]
  have hlin : MeasurePreserving (fun y : rootPat p → ℂ => M *ᵥ y) volume volume := by
    let f : (rootPat p → ℂ) →ₗ[ℝ] (rootPat p → ℂ) := (Matrix.toLin' M).restrictScalars ℝ
    have hf : LinearMap.det f = 1 := by
      rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', hdet, map_one]
    refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (rootPat p → ℂ)) (f := f) (by rw [hf]; simp)
    rw [hf] at this
    have h3 : Measure.map (fun y : rootPat p → ℂ => M *ᵥ y) volume = ENNReal.ofReal |(1 : ℝ)⁻¹| • volume := this
    simpa using h3
  refine ⟨fun y => (fun q : rootPat p => (u * v) q.1.1 q.1.2) + M *ᵥ y,
    (measurePreserving_add_left volume _).comp hlin, fun X hX => ?_⟩
  funext q
  have e : u * X * v = u * v + u * (X - 1) * v := by noncomm_ring
  rw [e, Matrix.add_apply]
  change _ = (u * v) q.1.1 q.1.2 + ∑ c : rootPat p, M q c * X c.1.1 c.1.2
  congr 1
  have hq := (mem_rootPat p q.1).1 q.2
  have e2 : (u * (X - 1) * v) q.1.1 q.1.2 =
      ∑ c : Fin (r + 1) × Fin (r + 1), u q.1.1 c.1 * v c.2 q.1.2 * (X - 1) c.1 c.2 := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e2, ← Finset.sum_subset (Finset.subset_univ (rootPat p)), ← Finset.sum_coe_sort]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.sub_apply, Matrix.one_apply_ne ((mem_rootPat p c.1).1 c.2).1.ne, sub_zero]
  · intro c _ hc
    rw [mem_rootPat] at hc
    by_cases h1 : c.1 < q.1.1
    · rw [hu.1 _ _ h1]; ring
    by_cases h2 : q.1.2 < c.2
    · rw [hv.1 _ _ h2]; ring
    rcases lt_trichotomy c.1 c.2 with h | h | h
    · exfalso
      refine hc ⟨h, ?_⟩
      have a1 := blockIdx_mono p.1 _ _ (Fin.le_def.1 (not_lt.1 h1))
      have a2 := blockIdx_mono p.1 _ _ (Fin.le_def.1 (not_lt.1 h2))
      have a3 := blockIdx_mono p.1 _ _ (Fin.le_def.1 h.le)
      omega
    · rw [h, Matrix.sub_apply, hX.2, Matrix.one_apply_eq]; ring
    · rw [Matrix.sub_apply, hX.1 _ _ h, Matrix.one_apply_ne h.ne']; ring
end GlobalTheory.SnMass.RootUniq
