-- Prove2me | Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:17:07.795912+00:00
-- url     : https://prove2.me/theorems/0ce31545-2420-408b-8588-a495183a6f97
-- title:
--   One Vector Cc Of Siegel Weil
-- statement:
--   Definitions and structural lemmas for One Vector Cc Of Siegel Weil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
section Transport
variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]
end Transport
section Field
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem sigma_sigma (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := ⟨(IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom⟩
  apply τ.injective
  rw [h.2.2.2 τ, h.2.2.2 τ, star_star]
theorem exists_not_fixed_of_isCMExt (h : IsCMExt F E σ) : ∃ y : E, σ y ≠ y := by
  by_contra hno
  push Not at hno
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have hc := h.2.1.isComplex w
  rw [InfinitePlace.isComplex_iff] at hc
  apply hc
  rw [ComplexEmbedding.isReal_iff]
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq, starRingEnd_apply, ← h.2.2.2, hno]
theorem exists_witt_eq_teich_add_p_teich_frob_symm_add_p_sq_mul (h : IsCMExt F E σ) :
    ∃ w : E, σ w = -w ∧ ∀ x : E, ∃ a b : F, x = algebraMap F E a + algebraMap F E b * w := by
  obtain ⟨y, hy⟩ := exists_not_fixed_of_isCMExt h
  refine ⟨y - σ y, by rw [map_sub, sigma_sigma h]; ring, ?_⟩
  have hw : y - σ y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hli : LinearIndependent F ![(1 : E), y - σ y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have h2 := congrArg σ hst
    simp only [map_add, map_mul, AlgHom.commutes, map_sub, sigma_sigma h, map_zero] at h2
    have h3 : (2 : E) * algebraMap F E t * (y - σ y) = 0 := by linear_combination hst - h2
    have ht : algebraMap F E t = 0 := by
      rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 two_ne_zero
        · exact h5
      · exact absurd h4 hw
    have ht' : t = 0 := (algebraMap F E).injective (by rw [ht, map_zero])
    subst ht'
    refine ⟨(algebraMap F E).injective ?_, rfl⟩
    simpa using hst
  have hsp := hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, h.2.2.1])
  intro x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hsp ▸ Submodule.mem_top : x ∈ _)
  refine ⟨c 0, c 1, ?_⟩
  rw [← hc, Fin.sum_univ_two]
  simp [Algebra.smul_def]
theorem add_sigma (h : IsCMExt F E σ) (x : E) : x + σ x = algebraMap F E (Algebra.trace F E x) := by
  obtain ⟨w, hw, hdec⟩ := exists_witt_eq_teich_add_p_teich_frob_symm_add_p_sq_mul h
  have htw : Algebra.trace F E w = 0 := by
    let σe : E ≃ₐ[F] E := AlgEquiv.ofAlgHom σ σ (AlgHom.ext fun z => sigma_sigma h z)
      (AlgHom.ext fun z => sigma_sigma h z)
    have h1 := Algebra.trace_eq_of_algEquiv σe w
    change Algebra.trace F E (σ w) = _ at h1
    rw [hw, map_neg] at h1
    have h2 : (2 : F) * Algebra.trace F E w = 0 := by linear_combination -h1
    simpa using h2
  obtain ⟨a, b, rfl⟩ := hdec x
  have e1 : σ (algebraMap F E a + algebraMap F E b * w) = algebraMap F E a - algebraMap F E b * w := by
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hw]
    ring
  have e2 : Algebra.trace F E (algebraMap F E a + algebraMap F E b * w) = 2 * a := by
    rw [map_add, ← Algebra.smul_def, map_smul, htw, smul_zero, add_zero, Algebra.trace_algebraMap, h.2.2.1, nsmul_eq_mul,
      Nat.cast_ofNat]
  rw [e1, e2, map_mul, map_ofNat]
  ring
variable (R : Type) [CommRing R] [Algebra F R]
theorem trace_tmul (r : R) (x : E) :
    Algebra.trace R (R ⊗[F] E) (r ⊗ₜ[F] x) = r * algebraMap F R (Algebra.trace F E x) := by
  have e : r ⊗ₜ[F] x = r • ((1 : R) ⊗ₜ[F] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, smul_eq_mul]
  congr 1
  rw [Algebra.trace_apply, Algebra.trace_apply]
  have hl : Algebra.lmul R (R ⊗[F] E) ((1 : R) ⊗ₜ[F] x) = (Algebra.lmul F E x).baseChange R := by
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a y => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  rw [hl, LinearMap.trace_baseChange]
theorem add_sigR (h : IsCMExt F E σ) (z : R ⊗[F] E) :
    z + sigR R σ z = algebraMap R (R ⊗[F] E) (Algebra.trace R (R ⊗[F] E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    rw [trace_tmul]
    have hs : sigR R σ (r ⊗ₜ[F] x) = r ⊗ₜ[F] σ x := by simp [sigR]
    rw [hs, ← TensorProduct.tmul_add, add_sigma h, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_eq_smul_one (A := E),
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; abel
theorem sigR_algebraMap (t : R) : sigR R σ (algebraMap R (R ⊗[F] E) t) = algebraMap R (R ⊗[F] E) t := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  show (Algebra.TensorProduct.map (AlgHom.id F R) σ) (t ⊗ₜ[F] (1 : E)) = t ⊗ₜ[F] (1 : E)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
theorem half_two : algebraMap F R (1 / 2) * 2 = 1 := by
  rw [show (2 : R) = algebraMap F R 2 from (map_ofNat _ 2).symm, ← map_mul]
  norm_num
theorem fixed_eq (h : IsCMExt F E σ) {z : R ⊗[F] E} (hz : sigR R σ z = z) :
    algebraMap R (R ⊗[F] E) (algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) z) = z := by
  rw [map_mul, ← add_sigR R h z, hz]
  have h2 := congrArg (algebraMap R (R ⊗[F] E)) (half_two (F := F) R)
  rw [map_mul, map_one, map_ofNat] at h2
  linear_combination z * h2
theorem half_trace (h : IsCMExt F E σ) (t : R) :
    algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) (algebraMap R (R ⊗[F] E) t) = t := by
  have e : algebraMap R (R ⊗[F] E) t = t ⊗ₜ[F] (1 : E) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [e, trace_tmul, ← map_one (algebraMap F E), Algebra.trace_algebraMap, h.2.2.1, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat, map_ofNat]
  linear_combination t * half_two (F := F) R
variable [TopologicalSpace R] [IsTopologicalRing R]
theorem isModTop : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
def hermOne (h : IsCMExt F E σ) : R ≃ₜ+ HermR R σ 1 where
  toFun t := ⟨fun _ _ => algebraMap R (R ⊗[F] E) t, fun _ _ => sigR_algebraMap R t⟩
  invFun S := algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) (S.1 0 0)
  left_inv t := half_trace R h t
  right_inv S := by
    apply Subtype.ext
    funext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact fixed_eq R h (S.2 0 0)
  map_add' s t := by
    apply Subtype.ext
    funext a b
    exact map_add _ s t
  continuous_toFun := by
    haveI := isModTop (F := F) (E := E) R
    haveI : ContinuousSMul R (R ⊗[F] E) := IsModuleTopology.toContinuousSMul _ _
    refine Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun _ => ?_) _
    simp only [Algebra.algebraMap_eq_smul_one]
    fun_prop
  continuous_invFun := by
    haveI := isModTop (F := F) (E := E) R
    refine continuous_const.mul ((IsModuleTopology.continuous_of_linearMap (Algebra.trace R (R ⊗[F] E))).comp ?_)
    exact (continuous_apply_apply 0 0).comp continuous_subtype_val
end Field
section Sd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [BorelSpace R]
end Sd
end GlobalTheory.GaussMean.OneVec
namespace GlobalTheory.GaussMean
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice OneVec
end GlobalTheory.GaussMean


