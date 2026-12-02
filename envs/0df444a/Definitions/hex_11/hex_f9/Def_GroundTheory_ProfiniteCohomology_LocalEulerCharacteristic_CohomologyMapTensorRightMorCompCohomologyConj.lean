-- Prove2me | Definitions.hex_11.hex_f9.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T11:00:41.293629+00:00
-- url     : https://prove2.me/theorems/11f9e045-bf26-57aa-b076-de0a235c94b0
-- title:
--   Cohomology Map Tensor Right Mor Comp Cohomology Conj
-- statement:
--   Definitions and structural lemmas for Cohomology Map Tensor Right Mor Comp Cohomology Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CohomologyMapTensorRightMorCompCohomologyConj.lean

import Mathlib
import Definitions.hex_f8.hex_db.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_TwistDefs
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_2f.hex_68.Thm_GroundTheory_ProfCoh_cohomologyConjRep_mk
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_55.hex_ff.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_congr
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_73.hex_30.Thm_GroundTheory_ProfCoh_mem_cohomologyConjInvariants_iff
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_69.hex_01.Thm_GroundTheory_ProfCoh_twistMap_tmul
import Theorems.hex_ba.hex_0e.Thm_GroundTheory_ProfCoh_twistResMap_tmul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Equiv
variable (T : Rep.{u} k G) [IsDiscreteRep T] {M : Rep.{u} k G} [IsDiscreteRep M]
  (hM : ∀ (g : G) (m : M), M.ρ g m = m)
include hM
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep T] [IsDiscreteRep M] in

theorem form_invariant_of_forall_eq (f : M →ₗ[k] k) (g : G) (m : M) : f (M.ρ g m) = f m := by
  rw [hM]
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep T] [IsDiscreteRep M] in

theorem tensorRightMor_comp_tensorFormMor (m : M) (f : M →ₗ[k] k) :
    tensorRightMor T m (fun g => hM g m) ≫
        tensorFormMor T f (form_invariant_of_forall_eq hM f) = f m • 𝟙 T := by
  ext t
  change f m • t = f m • t
  rfl
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep T] [IsDiscreteRep M] in

theorem sum_tensorFormMor_comp_tensorRightMor {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) :
    ∑ i, tensorFormMor T (b.coord i) (form_invariant_of_forall_eq hM _) ≫
        tensorRightMor T (b i) (fun g => hM g (b i)) = 𝟙 (T ⊗ M) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro t m
  rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
  change ∑ i, (b.coord i m • t) ⊗ₜ[k] b i = t ⊗ₜ[k] m
  simp_rw [Module.Basis.coord_apply, TensorProduct.smul_tmul]
  rw [← TensorProduct.tmul_sum, b.sum_repr]
noncomputable def twistInv {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) (n : ℕ) :
    cohomology (T ⊗ M) n →ₗ[k] TensorProduct k (cohomology T n) M :=
  ∑ i, (TensorProduct.mk k (cohomology T n) M).flip (b i) ∘ₗ
    (cohomologyMap (tensorFormMor T (b.coord i) (form_invariant_of_forall_eq hM _)) n).hom
theorem twistMap_comp_twistInv {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) (n : ℕ) :
    twistMap T hM n ∘ₗ twistInv T hM b n = LinearMap.id := by
  ext y
  simp only [twistInv, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    LinearMap.flip_apply, TensorProduct.mk_apply, twistMap_tmul, LinearMap.id_apply]
  simp_rw [← ModuleCat.comp_apply, ← cohomologyMap_comp]
  rw [← LinearMap.sum_apply, ← ModuleCat.hom_sum, ← cohomologyMap_sum,
    sum_tensorFormMor_comp_tensorRightMor, cohomologyMap_id]
  rfl
theorem twistInv_comp_twistMap {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) (n : ℕ) :
    twistInv T hM b n ∘ₗ twistMap T hM n = LinearMap.id := by
  apply TensorProduct.ext'
  intro x m
  simp only [twistInv, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, twistMap_tmul, LinearMap.id_apply]
  simp_rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, tensorRightMor_comp_tensorFormMor,
    cohomologyMap_smul, cohomologyMap_id, ModuleCat.hom_smul, LinearMap.smul_apply,
    Module.Basis.coord_apply, TensorProduct.smul_tmul]
  rw [← TensorProduct.tmul_sum, b.sum_repr]
  rfl
noncomputable def twistEquiv [Module.Free k M] [Module.Finite k M] (n : ℕ) :
    TensorProduct k (cohomology T n) M ≃ₗ[k] cohomology (T ⊗ M) n :=
  LinearEquiv.ofLinearMap (twistMap T hM n) (twistInv T hM (Module.Free.chooseBasis k M) n)
    (twistMap_comp_twistInv T hM _ n) (twistInv_comp_twistMap T hM _ n)
theorem twistMap_bijective [Module.Free k M] [Module.Finite k M] (n : ℕ) :
    Function.Bijective (twistMap T hM n) :=
  (twistEquiv T hM n).bijective
end Equiv
section Subgroup
variable (N : Subgroup G) (T M : Rep.{u} k G) [IsDiscreteRep T] [IsDiscreteRep M]
  (hM : ∀ (g : N) (m : M), M.ρ g m = m)
theorem cohomologyMap_resTensorIso_inv_bijective (n : ℕ) :
    Function.Bijective (cohomologyMap (resTensorIso N.subtype T M).inv n).hom := by
  refine Function.bijective_iff_has_inverse.2
    ⟨(cohomologyMap (resTensorIso N.subtype T M).hom n).hom, fun x => ?_, fun x => ?_⟩
  · rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, Iso.inv_hom_id, cohomologyMap_id]
    rfl
  · rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, Iso.hom_inv_id, cohomologyMap_id]
    rfl
noncomputable def twistResEquiv [Module.Free k M] [Module.Finite k M] (n : ℕ) :
    TensorProduct k (cohomology (Rep.res N.subtype T) n) M ≃ₗ[k]
      cohomology (Rep.res N.subtype (T ⊗ M)) n :=
  LinearEquiv.ofBijective (twistResMap N T M hM n)
    ((cohomologyMap_resTensorIso_inv_bijective N T M n).comp
      (twistMap_bijective (M := Rep.res N.subtype M) (Rep.res N.subtype T) hM n))
variable [N.Normal]
theorem cohomologyMap_tensorRightMor_comp_cohomologyConj (n : ℕ) (g : G) (m : M) :
    cohomologyMap (tensorRightMor (M := Rep.res N.subtype M) (Rep.res N.subtype T) m
        (fun h => hM h m) ≫ (resTensorIso N.subtype T M).inv) n ≫ cohomologyConj (T ⊗ M) N n g =
      cohomologyConj T N n g ≫
        cohomologyMap (tensorRightMor (M := Rep.res N.subtype M) (Rep.res N.subtype T) (M.ρ g m)
          (fun h => hM h _) ≫ (resTensorIso N.subtype T M).inv) n := by
  rw [← cohomologyMapAlong_id_eq_cohomologyMap, ← cohomologyMapAlong_id_eq_cohomologyMap,
    cohomologyConj, cohomologyConj, ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
  refine cohomologyMapAlong_congr _ _ _ _ (by ext s; simp) (fun a => ?_) n
  change (T ⊗ M).ρ g (a ⊗ₜ[k] m) = T.ρ g a ⊗ₜ[k] M.ρ g m
  rfl
theorem cohomologyConj_twistResMap_tmul (n : ℕ) (g : G)
    (x : cohomology (Rep.res N.subtype T) n) (m : M) :
    (cohomologyConj (T ⊗ M) N n g).hom (twistResMap N T M hM n (x ⊗ₜ[k] m)) =
      twistResMap N T M hM n ((cohomologyConj T N n g).hom x ⊗ₜ[k] M.ρ g m) := by
  rw [twistResMap_tmul, twistResMap_tmul, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    cohomologyMap_tensorRightMor_comp_cohomologyConj]
theorem cohomologyConj_comp_twistResMap (n : ℕ) (g : G) :
    (cohomologyConj (T ⊗ M) N n g).hom ∘ₗ twistResMap N T M hM n =
      twistResMap N T M hM n ∘ₗ TensorProduct.map (cohomologyConj T N n g).hom (M.ρ g) := by
  apply TensorProduct.ext'
  intro x m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
  exact cohomologyConj_twistResMap_tmul N T M hM n g x m
theorem cohomologyConj_twistResEquiv [Module.Free k M] [Module.Finite k M] (n : ℕ) (g : G)
    (z : TensorProduct k (cohomology (Rep.res N.subtype T) n) M) :
    (cohomologyConj (T ⊗ M) N n g).hom (twistResEquiv N T M hM n z) =
      twistResEquiv N T M hM n (TensorProduct.map (cohomologyConj T N n g).hom (M.ρ g) z) :=
  LinearMap.congr_fun (cohomologyConj_comp_twistResMap N T M hM n g) z
noncomputable def quotientRep : Representation k (G ⧸ N) M :=
  QuotientGroup.lift N M.ρ fun g hg => by
    ext m
    exact hM ⟨g, hg⟩ m
omit [IsDiscreteRep T] [IsDiscreteRep M] [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem quotientRep_mk (g : G) (m : M) : quotientRep N M hM (g : G ⧸ N) m = M.ρ g m :=
  rfl
variable [CompactSpace N]
theorem twistResEquiv_cohomologyConjRep [Module.Free k M] [Module.Finite k M] (n : ℕ)
    (q : G ⧸ N) (z : TensorProduct k (cohomology (Rep.res N.subtype T) n) M) :
    cohomologyConjRep (T ⊗ M) N n q (twistResEquiv N T M hM n z) =
      twistResEquiv N T M hM n
        (((cohomologyConjRep T N n).tprod (quotientRep N M hM)) q z) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [cohomologyConjRep_mk, cohomologyConj_twistResEquiv, Representation.tprod_apply]
    congr 2
    apply TensorProduct.ext'
    intro x m
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, cohomologyConjRep_mk, quotientRep_mk]
noncomputable def twistInvariantsEquiv [Module.Free k M] [Module.Finite k M] (n : ℕ) :
    ((cohomologyConjRep T N n).tprod (quotientRep N M hM)).invariants ≃ₗ[k]
      cohomologyConjInvariants (T ⊗ M) N n :=
  (twistResEquiv N T M hM n).ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv, mem_cohomologyConjInvariants_iff, Representation.mem_invariants,
      Representation.mem_invariants]
    refine ⟨fun h q => ?_, fun h q => ?_⟩
    · rw [← LinearEquiv.apply_symm_apply (twistResEquiv N T M hM n) y,
        twistResEquiv_cohomologyConjRep, h q]
    · apply (twistResEquiv N T M hM n).injective
      rw [← twistResEquiv_cohomologyConjRep, LinearEquiv.apply_symm_apply, h q])
end Subgroup
end GroundTheory.ProfCoh


