-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ffa_kmap_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:28.6166+00:00
-- url     : https://prove2.me/submissions/6bb73999-1bf5-4941-8e27-b236af71914c

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Theorems.hex_74.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_Kset
import Theorems.hex_8b.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_rreg_adj
import Theorems.hex_31.hex_f8.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_ffa_op_adj__ee6df20290cf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9f.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_schur
import Theorems.hex_9c.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_datumEmbedding_mem_Hlam
import Theorems.hex_8b.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_isKTypeOf_map_iff
import Theorems.hex_77.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_mir_Kset_eq
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding
import Theorems.hex_93.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_lowK
import Theorems.hex_b1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_subtype_sigLam
import Theorems.hex_fb.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_uniformisationL2_injective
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


section
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
section General
section Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Smooth
end General
section KMap
variable {Λ : Fin n → ℝ}
end KMap
section Psi
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
private theorem inner_uniformisationL2_eq_norm_sq_mul_inner (hP : IsPsiFor ε lam T Ψ) (v' u : T.V) :
    inner ℂ (uniformisationL2 ε Ψ v₀ v') (uniformisationL2 ε Ψ v₀ u) = ((‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 : ℝ) : ℂ) * inner ℂ v' u := by
  let J : T.V →L[ℂ] L2 ε := LinearMap.toContinuousLinearMap (ffaJ hP v₀)
  have hJ : ∀ v, J v = uniformisationL2 ε Ψ v₀ v := fun v => rfl
  let A : T.V →L[ℂ] T.V := (ContinuousLinearMap.adjoint J).comp J
  have hA : ∀ a b : T.V, inner ℂ a (A b) = inner ℂ (uniformisationL2 ε Ψ v₀ a) (uniformisationL2 ε Ψ v₀ b) := by
    intro a b
    show inner ℂ a ((ContinuousLinearMap.adjoint J) (J b)) = _
    rw [ContinuousLinearMap.adjoint_inner_right, hJ, hJ]
  have hcomm : ∀ k, T.op k * A = A * T.op k := by
    intro k
    refine ContinuousLinearMap.ext fun b => ?_
    refine ext_inner_left ℂ fun a => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ffa_op_adj' T k a (A b), hA, hA,
      ← rightRegular_datumEmbedding hP v₀ a k⁻¹, ← rightRegular_datumEmbedding hP v₀ b k, ffa_rreg_adj, inv_inv]
  obtain ⟨c, hc⟩ := CompactHaarProbability.schur T A hcomm
  have hform : ∀ a b : T.V, inner ℂ (uniformisationL2 ε Ψ v₀ a) (uniformisationL2 ε Ψ v₀ b) = c * inner ℂ a b := by
    intro a b
    rw [← hA, hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right]
  have hc' : c = ((‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := hform T.w T.w
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, T.w_norm] at h1
    first
    | (push_cast at h1 ⊢; linear_combination -h1)
    | (simp only [one_pow, mul_one, map_one] at h1; push_cast; exact h1.symm.trans (by push_cast; ring))
    | (simp at h1 ⊢; linear_combination -h1)
  rw [hform, hc']
end Psi
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0)
    (B : T.V →ₗ[ℂ] L2 ε) (hB : ∀ (k : S7.KG ε) (v : T.V), B (T.op k v) = rreg ε (S7.toMK k) (B v))
    (hrange : ∀ v, B v ∈ Hlam ε Ψ v₀)
    (horth : ∀ v v' : T.V, inner ℂ (B v') (uniformisationL2 ε Ψ v₀ v) = 0) : B = 0 := by
  classical
  let J : T.V →L[ℂ] L2 ε := LinearMap.toContinuousLinearMap (ffaJ hP v₀)
  let Jd : L2 ε →L[ℂ] T.V := ContinuousLinearMap.adjoint J
  have hJd : ∀ (y : L2 ε) (v : T.V), inner ℂ v (Jd y) = inner ℂ (uniformisationL2 ε Ψ v₀ v) y := by
    intro y v
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hJdk : ∀ (k : S7.KG ε) (y : L2 ε), Jd (rreg ε (S7.toMK k) y) = T.op k (Jd y) := by
    intro k y
    refine ext_inner_left ℂ fun v => ?_
    rw [hJd, ffa_op_adj' T k v (Jd y), hJd, ← rightRegular_datumEmbedding hP v₀ v k⁻¹, ffa_rreg_adj, inv_inv]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((‖uniformisationL2 ε Ψ v₀ T.w‖ ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hJdJ : ∀ v, Jd (uniformisationL2 ε Ψ v₀ v) = c • v := by
    intro v
    refine ext_inner_left ℂ fun u => ?_
    rw [hJd, inner_uniformisationL2_eq_norm_sq_mul_inner hP u v, inner_smul_right, hc]
  have hw0 : T.w ≠ 0 := by
    intro h
    have h1 := T.w_norm
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hc0 : c ≠ 0 := by
    have hj : uniformisationL2 ε Ψ v₀ T.w ≠ 0 := by
      intro h
      apply hw0
      apply uniformisationL2_injective hP hv₀
      rw [h]
      exact (map_zero (ffaJ hP v₀)).symm
    rw [hc]
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hj))
  let φ : Hlam ε Ψ v₀ →ₗ[ℂ] Hlam ε Ψ v₀ :=
    LinearMap.id + (B.codRestrict (Hlam ε Ψ v₀) hrange).comp
      ((Jd : L2 ε →ₗ[ℂ] T.V).comp (Hlam ε Ψ v₀).subtype)
  have hφ : ∀ x : Hlam ε Ψ v₀, ((φ x : Hlam ε Ψ v₀) : L2 ε) = (x : L2 ε) + B (Jd (x : L2 ε)) := fun x => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (x : L2 ε) + B (Jd (x : L2 ε)) = 0 := by
      rw [← hφ, hx]
      rfl
    have hxe : (x : L2 ε) = -B (Jd (x : L2 ε)) := eq_neg_of_add_eq_zero_left hx'
    have hJx : Jd (x : L2 ε) = 0 := by
      refine ext_inner_left ℂ fun v => ?_
      rw [hJd, inner_zero_right, hxe, inner_neg_right, ← inner_conj_symm, horth, map_zero, neg_zero]
    apply Subtype.ext
    rw [hJx, map_zero, add_zero] at hx'
    exact hx'
  have hint : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, φ (sigLam ε Ψ v₀ g x) = sigLam ε Ψ v₀ g (φ x) := by
    intro g hg x
    have h1 := subtype_sigLam hgap hP hv₀ g hg x
    have h2 := subtype_sigLam hgap hP hv₀ g hg (φ x)
    obtain ⟨k, hk⟩ : ∃ k : S7.KG ε, S7.toMK k = g := by
      first
      | exact ffa_Kset hg
      | exact ffa_Kset (by rw [← mir_Kset_eq]; exact hg)
      | exact ffa_Kset (by simpa [Kset, Formalism.REAL.Kset] using hg)
    apply Subtype.ext
    simp only [Submodule.coe_subtype] at h1 h2
    rw [h2, hφ, hφ, h1, ← hk, hJdk, hB, map_add]
  have hK := sigLam_lowK hgap hP hv₀
  have hmap : Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ v₀) (Formalism.QuantumDeterminants.lowK ε lam) ((lowKSubLam ε Ψ v₀).map φ) :=
    (isKTypeOf_map_iff φ hinj hint _ _).1 hK.1
  have heq := hK.2 _ hmap
  have hlow : ∀ y : Hlam ε Ψ v₀, y ∈ lowKSubLam ε Ψ v₀ →
      (y : L2 ε) ∈ Submodule.span ℂ (Set.range (uniformisationL2 ε Ψ v₀)) := by
    intro y hy
    have hy' : (Hlam ε Ψ v₀).subtype y ∈ (datumV ε Ψ v₀).map (smD ε (rreg ε)).subtype := hy
    obtain ⟨z, hz, hzy⟩ := hy'
    have hz' : (z : L2 ε) ∈ Submodule.span ℂ (Set.range (uniformisationL2 ε Ψ v₀)) := hz
    have hzy' : (z : L2 ε) = (y : L2 ε) := hzy
    rw [← hzy']
    exact hz'
  have hJlow : ∀ v, (⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_Hlam hP v⟩ : Hlam ε Ψ v₀) ∈ lowKSubLam ε Ψ v₀ := by
    intro v
    show (Hlam ε Ψ v₀).subtype ⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_Hlam hP v⟩ ∈
      (datumV ε Ψ v₀).map (smD ε (rreg ε)).subtype
    exact ⟨⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_smooth hP v₀ v⟩, Submodule.subset_span ⟨v, rfl⟩, rfl⟩
  have hspan : ∀ v, Submodule.span ℂ (Set.range (uniformisationL2 ε Ψ v₀)) ≤ LinearMap.ker ((innerSL ℂ (B v) : L2 ε →L[ℂ] ℂ) : L2 ε →ₗ[ℂ] ℂ) := by
    intro v
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    first
    | exact horth u v
    | exact LinearMap.mem_ker.2 (by simpa using horth u v)
  refine LinearMap.ext fun v => ?_
  have hmem : φ ⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_Hlam hP v⟩ ∈ lowKSubLam ε Ψ v₀ := by
    rw [← heq]
    exact Submodule.mem_map_of_mem (hJlow v)
  have h1 := hlow _ hmem
  have h2 := hlow _ (hJlow v)
  rw [hφ] at h1
  have h3 : c • B v ∈ Submodule.span ℂ (Set.range (uniformisationL2 ε Ψ v₀)) := by
    have h4 := Submodule.sub_mem _ h1 h2
    have h5 : uniformisationL2 ε Ψ v₀ v + B (Jd (uniformisationL2 ε Ψ v₀ v)) - uniformisationL2 ε Ψ v₀ v = c • B v := by
      rw [hJdJ, map_smul, add_sub_cancel_left]
    rw [← h5]
    exact h4
  have h6 : inner ℂ (B v) (c • B v) = 0 := by
    first
    | exact hspan v h3
    | simpa using LinearMap.mem_ker.1 (hspan v h3)
  rw [inner_smul_right] at h6
  have h7 : inner ℂ (B v) (B v) = 0 := (mul_eq_zero.1 h6).resolve_left hc0
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.1 h7
end ReciprocityTheory.ChartRestriction.DS
