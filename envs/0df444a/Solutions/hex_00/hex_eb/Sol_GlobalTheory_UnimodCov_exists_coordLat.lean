-- Prove2me | solution 1 for GlobalTheory.UnimodCov.exists_coordLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:59:30.736343+00:00
-- url     : https://prove2.me/submissions/7377267e-9a52-450b-886d-a52ada2735b8

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularLatticeFundamentalSetVolume
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_HomCovolume_HasCov_of_det
import Theorems.hex_93.hex_77.Thm_GlobalTheory_HomCovolume_HasCov_of_measurePreserving
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_HomCovolume_det_real_mulVec
import Theorems.hex_61.hex_07.Thm_GlobalTheory_HomCovolume_measurePreserving_of_ball
import Theorems.hex_47.hex_75.Thm_GlobalTheory_IdealFund_exists_lat
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UnimodCov
open GlobalTheory.HomCovolume
attribute [local instance] GlobalTheory.HomCovolume.haar_two
namespace GlobalTheory.UnimodCov
theorem _root_.solution (K : Type) [Field K] [NumberField K] (hK : IsTotallyComplex K) (ι : Type) [Fintype ι]
    (σ : ι → (K →+* ℂ)) (hσ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (σ v) = w) (m : ℕ)
    (a : Fin m → FractionalIdeal (𝓞 K)⁰ K) (ha : ∀ i, a i ≠ 0)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ v, (A v).det ≠ 0) :
    ∃ Λ : Submodule ℤ (ι → Fin m → ℂ),
      (∀ z, z ∈ Λ ↔ ∃ y : Fin m → K, (∀ i, y i ∈ a i) ∧ ∀ v, z v = A v *ᵥ fun i => σ v (y i)) ∧
      HasCov volume Λ ((∏ i, (FractionalIdeal.absNorm (a i) : ℝ) * Formalism.HermitianLatticesTheory.vInv K ^ Fintype.card ι) *
        ∏ v, ‖(A v).det‖ ^ 2) := by
  choose L hL hcov using fun i => GlobalTheory.IdealFund.exists_lat K hK ι σ hσ (a i) (ha i)
  let e₀ : (ι → Fin m → ℂ) ≃ₗ[ℝ] (Fin m → ι → ℂ) :=
    { toFun := fun z i v => z v i, invFun := fun z v i => z i v, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hmp : MeasurePreserving e₀.toContinuousLinearEquiv volume volume := by
    refine measurePreserving_of_ball _ _ _ (fun x => ?_) ?_
    · simp only [pi_norm_le_iff_of_nonneg zero_le_one]
      exact forall_comm
    · simp [volume_pi_closedBall _ zero_le_one, ← pow_mul, mul_comm]
  have hΛ0 := HasCov.of_measurePreserving (L := ZLattice.comap ℝ (Submodule.pi Set.univ L)
    e₀.toContinuousLinearEquiv.toLinearMap) _ hmp (fun _ => Iff.rfl) (HasCov.pi hcov)
  let f : (ι → Fin m → ℂ) →ₗ[ℝ] (ι → Fin m → ℂ) :=
    LinearMap.pi fun v => ((Matrix.toLin' (A v)⁻¹).restrictScalars ℝ).comp (LinearMap.proj v)
  have hf : ∀ z v, f z v = (A v)⁻¹ *ᵥ z v := fun _ _ => rfl
  have hdet : LinearMap.det f = (∏ v, ‖(A v).det‖ ^ 2)⁻¹ := by
    rw [LinearMap.det_pi, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [det_real_mulVec, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, inv_pow]
  have hpos : 0 < ∏ v, ‖(A v).det‖ ^ 2 := Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.2 (hA v)) _
  let Λ : Submodule ℤ (ι → Fin m → ℂ) :=
    (ZLattice.comap ℝ (Submodule.pi Set.univ L) e₀.toContinuousLinearEquiv.toLinearMap).comap (f.restrictScalars ℤ)
  have h := HasCov.of_det f (L := Λ) (by rw [hdet]; exact (inv_pos.2 hpos).ne') (fun _ => Iff.rfl) hΛ0
  rw [hdet, abs_of_pos (inv_pos.2 hpos), div_inv_eq_mul] at h
  refine ⟨Λ, fun z => ?_, h⟩
  change (∀ i ∈ Set.univ, e₀ (f z) i ∈ L i) ↔ _
  simp only [Set.mem_univ, true_imp_iff, hL]
  change (∀ i, ∃ y ∈ a i, ∀ v, ((A v)⁻¹ *ᵥ z v) i = σ v y) ↔ _
  constructor
  · intro h1
    choose y hy hz using h1
    refine ⟨y, hy, fun v => ?_⟩
    have h2 : (A v)⁻¹ *ᵥ z v = fun i => σ v (y i) := funext fun i => hz i v
    rw [← h2, mulVec_mulVec, mul_nonsing_inv _ (hA v).isUnit, one_mulVec]
  · rintro ⟨y, hy, hz⟩ i
    refine ⟨y i, hy i, fun v => ?_⟩
    rw [hz v, mulVec_mulVec, nonsing_inv_mul _ (hA v).isUnit, one_mulVec]
end GlobalTheory.UnimodCov
