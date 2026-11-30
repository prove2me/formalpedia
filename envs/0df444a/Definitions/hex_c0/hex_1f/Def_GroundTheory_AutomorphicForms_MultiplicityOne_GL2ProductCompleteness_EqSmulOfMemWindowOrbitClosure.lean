-- Prove2me | Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:24:15.520123+00:00
-- url     : https://prove2.me/theorems/c01f5a8b-e106-5080-af71-30c006f07db1
-- title:
--   Eq Smul Of Mem Window Orbit Closure
-- statement:
--   Definitions and structural lemmas for Eq Smul Of Mem Window Orbit Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2ProductCompleteness/EqSmulOfMemWindowOrbitClosure.lean

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_f4.hex_d7.Thm_GroundTheory_Automorphic_ArchWhittaker_compr_comm
import Theorems.hex_7b.hex_7b.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_algebraMap_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_3d.hex_9f.Thm_GroundTheory_Automorphic_ArchWhittaker_inner_compr
import Theorems.hex_27.hex_41.Thm_GroundTheory_Automorphic_ArchWhittaker_star_compr
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_20.hex_43.Thm_GroundTheory_Automorphic_UnitaryRep_inner_map_left
import Theorems.hex_ef.hex_40.Thm_GroundTheory_Automorphic_UnitaryRep_inner_map_right
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate ComplexStarModule
open Set Function
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2ProductCompleteness
set_option linter.unusedSectionVars false
section Schur
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem eq_smul_one_of_commute_of_star [Nontrivial E] {S : Set (E →L[ℂ] E)}
    (hirr : ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ s ∈ S, ∀ v ∈ W, s v ∈ W) →
      W = ⊥ ∨ W = ⊤)
    {T : E →L[ℂ] E} (hT : ∀ s ∈ S, Commute T s) (hT' : ∀ s ∈ S, Commute (star T) s) :
    ∃ c : ℂ, T = c • (1 : E →L[ℂ] E) := by
  have hre : ∀ s ∈ S, Commute (ℜ T : E →L[ℂ] E) s := by
    intro s hs
    rw [realPart_apply_coe]
    exact ((hT s hs).add_left (hT' s hs)).smul_left _
  have him : ∀ s ∈ S, Commute (ℑ T : E →L[ℂ] E) s := by
    intro s hs
    rw [imaginaryPart_apply_coe]
    exact (((hT s hs).sub_left (hT' s hs)).smul_left _).smul_left _
  obtain ⟨a, ha⟩ := ArchWhittaker.eq_algebraMap_of_commute hirr (ℜ T).2 hre
  obtain ⟨b, hb⟩ := ArchWhittaker.eq_algebraMap_of_commute hirr (ℑ T).2 him
  refine ⟨a + Complex.I * b, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T, ha, hb]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, ← add_smul]
end Schur
variable {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (τ : UnitaryRep G V) (ι₁ : G₁ →* G) (ι₂ : G₂ →* G)
variable (D : Submodule ℂ V) [CompleteSpace D]
def compr (a : G₁) : D →L[ℂ] D :=
  D.orthogonalProjectionOnto ∘L ((τ (ι₁ a) : V →L[ℂ] V) ∘L D.subtypeL)
theorem inner_compr (a : G₁) (x y : D) :
    ⟪(y : V), (compr τ ι₁ D a x : V)⟫_ℂ = ⟪(y : V), τ (ι₁ a) x⟫_ℂ := by
  show ⟪(y : V), ((D.orthogonalProjectionOnto (τ (ι₁ a) (x : V)) : D) : V)⟫_ℂ = _
  rw [← Submodule.coe_inner, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
structure Splitting : Prop where
  irred : τ.IsIrreducible
  comm : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a
  gen : ∀ g, ∃ a b, ι₁ a * ι₂ b = g
  ne_bot : D ≠ ⊥
  inv : ∀ T : V →L[ℂ] V, (∀ a, Commute T (τ (ι₁ a))) → ∀ x ∈ D, T x ∈ D
  compr_comm : ∀ a a', Commute (compr τ ι₁ D a) (compr τ ι₁ D a')
variable {τ ι₁ ι₂ D}
theorem Splitting.mem₂ (hs : Splitting τ ι₁ ι₂ D) (b : G₂) {x : V} (hx : x ∈ D) :
    τ (ι₂ b) x ∈ D := by
  refine hs.inv _ (fun a => ?_) x hx
  show τ (ι₂ b) * τ (ι₁ a) = τ (ι₁ a) * τ (ι₂ b)
  rw [← UnitaryRep.map_mul, ← UnitaryRep.map_mul, hs.comm]
theorem Splitting.nontrivial (hs : Splitting τ ι₁ ι₂ D) : Nontrivial D := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff D).1 hs.ne_bot
  exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
def onWindow (hs : Splitting τ ι₁ ι₂ D) (b : G₂) : D →L[ℂ] D :=
  ((τ (ι₂ b) : V →L[ℂ] V) ∘L D.subtypeL).codRestrict D (fun x => hs.mem₂ b x.2)
@[simp] theorem coe_onWindow (hs : Splitting τ ι₁ ι₂ D) (b : G₂) (x : D) :
    ((onWindow hs b x : D) : V) = τ (ι₂ b) x := rfl
theorem inner_map_right_mem (a : G₁) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ⟪y, τ (ι₁ a) x⟫_ℂ = ⟪(⟨y, hy⟩ : D), compr τ ι₁ D a ⟨x, hx⟩⟫_ℂ := by
  rw [Submodule.coe_inner, inner_compr]
theorem window_irreducible (hs : Splitting τ ι₁ ι₂ D) (U : Submodule ℂ D) (hU : IsClosed (U : Set D))
    (h1 : ∀ a, ∀ x ∈ U, compr τ ι₁ D a x ∈ U) (h2 : ∀ b, ∀ x ∈ U, onWindow hs b x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  right
  obtain ⟨x', hx'U, hx'0⟩ := (Submodule.ne_bot_iff U).1 hU0
  have : CompleteSpace U := hU.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro y' hy'
  rw [Submodule.mem_bot]
  apply Subtype.ext
  refine ArchWhittaker.eq_zero_of_forall_inner_map hs.irred (x := (x' : V))
    (fun h => hx'0 (Subtype.ext h)) fun g => ?_
  obtain ⟨a, b, rfl⟩ := hs.gen g
  rw [UnitaryRep.map_mul_apply]
  have hz : onWindow hs b x' ∈ U := h2 b x' hx'U
  have key := inner_compr τ ι₁ D a (onWindow hs b x') y'
  rw [coe_onWindow] at key
  rw [← key, ← Submodule.coe_inner]
  have h0 : ⟪(compr τ ι₁ D a (onWindow hs b x') : D), y'⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal U y').1 hy' _ (h1 a _ hz)
  rw [← inner_conj_symm, h0, map_zero]
theorem star_compr (a : G₁) : star (compr τ ι₁ D a) = compr τ ι₁ D a⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, ← inner_conj_symm, inner_compr,
    inner_conj_symm, UnitaryRep.inner_map_left, map_inv, inv_inv, ← inner_compr]
theorem commute_compr_onWindow (hs : Splitting τ ι₁ ι₂ D) (a : G₁) (b : G₂) :
    Commute (compr τ ι₁ D a) (onWindow hs b) := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  show ⟪y, compr τ ι₁ D a (onWindow hs b x)⟫_ℂ = ⟪y, onWindow hs b (compr τ ι₁ D a x)⟫_ℂ
  rw [Submodule.coe_inner, inner_compr, coe_onWindow, Submodule.coe_inner, coe_onWindow,
    τ.inner_map_right (ι₂ b) (y : V), ← map_inv]
  set y₁ : D := ⟨τ (ι₂ b⁻¹) y, hs.mem₂ b⁻¹ y.2⟩
  have e1 : ⟪τ (ι₂ b⁻¹) (y : V), (compr τ ι₁ D a x : V)⟫_ℂ = ⟪(y₁ : V), τ (ι₁ a) x⟫_ℂ :=
    inner_compr τ ι₁ D a x y₁
  rw [e1]
  show _ = ⟪τ (ι₂ b⁻¹) (y : V), τ (ι₁ a) (x : V)⟫_ℂ
  rw [τ.inner_map_left (ι₂ b⁻¹), map_inv, inv_inv, ← UnitaryRep.map_mul_apply,
    ← UnitaryRep.map_mul_apply, hs.comm]
theorem exists_compr_eq_smul (hs : Splitting τ ι₁ ι₂ D) :
    ∃ c : G₁ → ℂ, ∀ a, compr τ ι₁ D a = c a • (1 : D →L[ℂ] D) := by
  have := hs.nontrivial
  set S : Set (D →L[ℂ] D) := range (compr τ ι₁ D) ∪ range (onWindow hs)
  have hirr : ∀ U : Submodule ℂ D, IsClosed (U : Set D) → (∀ s ∈ S, ∀ v ∈ U, s v ∈ U) →
      U = ⊥ ∨ U = ⊤ := fun U hU hinv =>
    window_irreducible hs U hU (fun a x hx => hinv _ (Or.inl ⟨a, rfl⟩) x hx)
      (fun b x hx => hinv _ (Or.inr ⟨b, rfl⟩) x hx)
  have hcs : ∀ a, ∀ s ∈ S, Commute (compr τ ι₁ D a) s := by
    rintro a s (⟨a', rfl⟩ | ⟨b, rfl⟩)
    · exact hs.compr_comm a a'
    · exact commute_compr_onWindow hs a b
  choose c hc using fun a => eq_smul_one_of_commute_of_star hirr (hcs a)
    (by rw [star_compr]; exact hcs a⁻¹)
  exact ⟨c, hc⟩
def Splitting.coeff (hs : Splitting τ ι₁ ι₂ D) (a : G₁) : ℂ := (exists_compr_eq_smul hs).choose a
theorem Splitting.compr_eq (hs : Splitting τ ι₁ ι₂ D) (a : G₁) :
    compr τ ι₁ D a = hs.coeff a • (1 : D →L[ℂ] D) :=
  (exists_compr_eq_smul hs).choose_spec a
theorem Splitting.inner_map_eq (hs : Splitting τ ι₁ ι₂ D) (a : G₁) {x y : V} (hx : x ∈ D)
    (hy : y ∈ D) : ⟪y, τ (ι₁ a) x⟫_ℂ = hs.coeff a * ⟪y, x⟫_ℂ := by
  rw [inner_map_right_mem a hx hy, hs.compr_eq]
  simp [inner_smul_right]
variable (τ ι₁) in

def comb (x : V) : (G₁ →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ (fun a => τ (ι₁ a) x)
theorem comb_apply (x : V) (f : G₁ →₀ ℂ) : comb τ ι₁ x f = f.sum fun a α => α • τ (ι₁ a) x :=
  Finsupp.linearCombination_apply ℂ f
theorem comb_add (x y : V) (f : G₁ →₀ ℂ) : comb τ ι₁ (x + y) f = comb τ ι₁ x f + comb τ ι₁ y f := by
  simp only [comb_apply, map_add, smul_add, Finsupp.sum_add]
theorem comb_smul (c : ℂ) (x : V) (f : G₁ →₀ ℂ) : comb τ ι₁ (c • x) f = c • comb τ ι₁ x f := by
  simp only [comb_apply, map_smul, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun a _ => smul_comm _ _ _
theorem inner_comb (hs : Splitting τ ι₁ ι₂ D) {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (f f' : G₁ →₀ ℂ) : ⟪comb τ ι₁ y f', comb τ ι₁ x f⟫_ℂ =
      (f'.sum fun b β => f.sum fun a α => conj β * α * hs.coeff (b⁻¹ * a)) * ⟪y, x⟫_ℂ := by
  rw [comb_apply, comb_apply, Finsupp.sum_inner, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [Finsupp.inner_sum, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [inner_smul_left, inner_smul_right, τ.inner_map_left, ← UnitaryRep.map_mul_apply,
    ← map_inv ι₁, ← map_mul ι₁, hs.inner_map_eq _ hx hy]
  ring
variable {v : V}
theorem inner_comb_eq (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) (f f' : G₁ →₀ ℂ) :
    ⟪comb τ ι₁ y f', comb τ ι₁ x f⟫_ℂ = ⟪comb τ ι₁ v f', comb τ ι₁ v f⟫_ℂ * ⟪y, x⟫_ℂ := by
  rw [inner_comb hs hx hy, inner_comb hs hv hv, inner_self_eq_norm_sq_to_K, hvn]
  simp
theorem norm_comb (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x : V} (hx : x ∈ D)
    (f : G₁ →₀ ℂ) : ‖comb τ ι₁ x f‖ = ‖x‖ * ‖comb τ ι₁ v f‖ := by
  have h := inner_comb_eq hs hv hvn hx hx f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖comb τ ι₁ x f‖ ^ 2 = ‖comb τ ι₁ v f‖ ^ 2 * ‖x‖ ^ 2 := by exact_mod_cast h
  have h'' : ‖comb τ ι₁ x f‖ ^ 2 = (‖x‖ * ‖comb τ ι₁ v f‖) ^ 2 := by rw [h', mul_pow, mul_comm]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h''
variable (τ ι₁) in

def orbitClosure (v : V) : Submodule ℂ V :=
  (Submodule.span ℂ (range fun a => τ (ι₁ a) v)).topologicalClosure
instance (v : V) : CompleteSpace (orbitClosure τ ι₁ v) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
theorem isClosed_orbitClosure (v : V) : IsClosed (orbitClosure τ ι₁ v : Set V) :=
  Submodule.isClosed_topologicalClosure _
theorem range_comb (x : V) :
    LinearMap.range (comb τ ι₁ x) = Submodule.span ℂ (range fun a => τ (ι₁ a) x) :=
  Finsupp.range_linearCombination ℂ
theorem comb_mem_orbitClosure (v : V) (f : G₁ →₀ ℂ) : comb τ ι₁ v f ∈ orbitClosure τ ι₁ v :=
  Submodule.le_topologicalClosure _ (range_comb (τ := τ) (ι₁ := ι₁) v ▸ LinearMap.mem_range_self _ f)
theorem mem_orbitClosure (v : V) (a : G₁) : τ (ι₁ a) v ∈ orbitClosure τ ι₁ v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)
variable (τ ι₁) in

def combW (v : V) : (G₁ →₀ ℂ) →ₗ[ℂ] orbitClosure τ ι₁ v :=
  (comb τ ι₁ v).codRestrict _ (comb_mem_orbitClosure v)
@[simp] theorem coe_combW (v : V) (f : G₁ →₀ ℂ) : (combW τ ι₁ v f : V) = comb τ ι₁ v f := rfl
theorem denseRange_combW (v : V) : DenseRange (combW τ ι₁ v) := by
  intro w
  have h2 : (w : V) ∈ closure ((Submodule.span ℂ (range fun a => τ (ι₁ a) v) : Submodule ℂ V) :
      Set V) := by
    rw [← Submodule.topologicalClosure_coe]; exact w.2
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  convert h2 using 2
  rw [← range_comb, LinearMap.coe_range, ← Set.range_comp]
  rfl
variable (τ ι₁) in

def tensorMap (v x : V) : orbitClosure τ ι₁ v →L[ℂ] V :=
  (comb τ ι₁ x).extendOfNorm (combW τ ι₁ v)
theorem tensorMap_combW (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x : V}
    (hx : x ∈ D) (f : G₁ →₀ ℂ) : tensorMap τ ι₁ v x (combW τ ι₁ v f) = comb τ ι₁ x f :=
  LinearMap.extendOfNorm_eq (denseRange_combW v) ⟨‖x‖, fun f => (norm_comb hs hv hvn hx f).le⟩ f
theorem inner_tensorMap (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) (w w' : orbitClosure τ ι₁ v) :
    ⟪tensorMap τ ι₁ v y w', tensorMap τ ι₁ v x w⟫_ℂ = ⟪(w' : V), (w : V)⟫_ℂ * ⟪y, x⟫_ℂ := by
  refine (denseRange_combW v).induction_on₂ (p := fun w' w =>
    ⟪tensorMap τ ι₁ v y w', tensorMap τ ι₁ v x w⟫_ℂ = ⟪(w' : V), (w : V)⟫_ℂ * ⟪y, x⟫_ℂ) ?_ ?_ w' w
  · exact isClosed_eq (((tensorMap τ ι₁ v y).continuous.comp continuous_fst).inner
      ((tensorMap τ ι₁ v x).continuous.comp continuous_snd))
      (((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  · intro f' f
    rw [tensorMap_combW hs hv hvn hy, tensorMap_combW hs hv hvn hx, inner_comb_eq hs hv hvn hx hy]
    rfl
theorem norm_tensorMap (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x : V}
    (hx : x ∈ D) (w : orbitClosure τ ι₁ v) : ‖tensorMap τ ι₁ v x w‖ = ‖x‖ * ‖w‖ := by
  have h := inner_tensorMap hs hv hvn hx hx w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖tensorMap τ ι₁ v x w‖ ^ 2 = ‖(w : V)‖ ^ 2 * ‖x‖ ^ 2 := by exact_mod_cast h
  have h'' : ‖tensorMap τ ι₁ v x w‖ ^ 2 = (‖x‖ * ‖w‖) ^ 2 := by
    rw [h', mul_pow, mul_comm]; rfl
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h''
theorem tensorMap_add (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x y : V}
    (hx : x ∈ D) (hy : y ∈ D) :
    tensorMap τ ι₁ v (x + y) = tensorMap τ ι₁ v x + tensorMap τ ι₁ v y := by
  refine LinearMap.extendOfNorm_unique (denseRange_combW v) ‖x + y‖
    (fun f => (norm_comb hs hv hvn (D.add_mem hx hy) f).le) _ ?_
  refine LinearMap.ext fun f => ?_
  show tensorMap τ ι₁ v x (combW τ ι₁ v f) + tensorMap τ ι₁ v y (combW τ ι₁ v f) = _
  rw [tensorMap_combW hs hv hvn hx, tensorMap_combW hs hv hvn hy, comb_add]
theorem tensorMap_smul (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x : V}
    (hx : x ∈ D) (c : ℂ) : tensorMap τ ι₁ v (c • x) = c • tensorMap τ ι₁ v x := by
  refine LinearMap.extendOfNorm_unique (denseRange_combW v) ‖c • x‖
    (fun f => (norm_comb hs hv hvn (D.smul_mem c hx) f).le) _ ?_
  refine LinearMap.ext fun f => ?_
  show c • tensorMap τ ι₁ v x (combW τ ι₁ v f) = _
  rw [tensorMap_combW hs hv hvn hx, comb_smul]
def tensorMapLin (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) :
    D →ₗ[ℂ] (orbitClosure τ ι₁ v →L[ℂ] V) where
  toFun x := tensorMap τ ι₁ v x
  map_add' x y := tensorMap_add hs hv hvn x.2 y.2
  map_smul' c x := tensorMap_smul hs hv hvn x.2 c
def tensorMapL (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) :
    D →L[ℂ] (orbitClosure τ ι₁ v →L[ℂ] V) where
  toLinearMap := tensorMapLin hs hv hvn
  cont := AddMonoidHomClass.continuous_of_bound (tensorMapLin hs hv hvn) 1 fun x => by
    show ‖tensorMap τ ι₁ v (x : V)‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w =>
      (norm_tensorMap hs hv hvn x.2 w).le
@[simp] theorem tensorMapL_apply (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) (x : D)
    (w : orbitClosure τ ι₁ v) : tensorMapL hs hv hvn x w = tensorMap τ ι₁ v x w := rfl
theorem map_mem_orbitClosure (a : G₁) {w : V} (hw : w ∈ orbitClosure τ ι₁ v) :
    τ (ι₁ a) w ∈ orbitClosure τ ι₁ v := by
  have hle : Submodule.span ℂ (range fun b => τ (ι₁ b) v) ≤
      (orbitClosure τ ι₁ v).comap ((τ (ι₁ a) : V →L[ℂ] V) : V →ₗ[ℂ] V) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    rw [← UnitaryRep.map_mul_apply, ← map_mul]
    exact mem_orbitClosure v (a * b)
  exact Submodule.topologicalClosure_minimal _ hle
    ((isClosed_orbitClosure v).preimage (τ (ι₁ a)).continuous) hw
variable (τ ι₁) in

def repW (hι₁ : Continuous ι₁) (v : V) : UnitaryRep G₁ (orbitClosure τ ι₁ v) :=
  (τ.compHom ι₁ hι₁).restrict (orbitClosure τ ι₁ v) (fun a _ hw => map_mem_orbitClosure a hw)
def repD (hs : Splitting τ ι₁ ι₂ D) (hι₂ : Continuous ι₂) : UnitaryRep G₂ D :=
  (τ.compHom ι₂ hι₂).restrict D (fun b _ hx => hs.mem₂ b hx)
end GL2ProductCompleteness
end
end GroundTheory.Automorphic


