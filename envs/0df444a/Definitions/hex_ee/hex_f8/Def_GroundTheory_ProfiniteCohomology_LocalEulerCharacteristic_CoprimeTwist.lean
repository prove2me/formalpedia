-- Prove2me | Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:37.218998+00:00
-- url     : https://prove2.me/theorems/eef85728-188e-5672-96de-28b143996033
-- title:
--   Coprime Twist
-- statement:
--   Definitions and structural lemmas for Coprime Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CoprimeTwist.lean

import Mathlib
import Definitions.hex_11.hex_f9.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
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
open CategoryTheory MonoidalCategory Representation
universe u
section Eval
variable {k G : Type u} [Field k] [Group G]
noncomputable abbrev homRep (T M : Rep.{u} k G) : Rep.{u} k G :=
  Rep.of (T.ρ.linHom M.ρ)
noncomputable def evalMor (T M : Rep.{u} k G) : T ⊗ homRep T M ⟶ M :=
  Rep.ofHom ⟨TensorProduct.lift (LinearMap.applyₗ (R := k) (M := T) (M₂ := M)), fun g => by
    ext t f
    change (M.ρ g ∘ₗ f ∘ₗ T.ρ g⁻¹) (T.ρ g t) = M.ρ g (f t)
    simp only [LinearMap.comp_apply]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]⟩
theorem evalMor_hom_tmul (T M : Rep.{u} k G) (t : T) (f : T →ₗ[k] M) :
    (evalMor T M).hom (t ⊗ₜ[k] f) = f t :=
  rfl
theorem evalMor_bijective (T M : Rep.{u} k G) (hT : Module.finrank k T = 1) :
    Function.Bijective (evalMor T M).hom := by
  have : Module.Finite k T := Module.finite_of_finrank_eq_succ hT
  let b : Module.Basis (Fin 1) k T := Module.finBasisOfFinrankEq k T hT
  set t₀ := b 0
  have ht : ∀ t : T, b.coord 0 t • t₀ = t := fun t => by
    simpa using b.sum_repr t
  have hext : ∀ f g : T →ₗ[k] M, f t₀ = g t₀ → f = g := fun f g h =>
    b.ext fun i => by fin_cases i; exact h
  let φ : TensorProduct k T (T →ₗ[k] M) →ₗ[k] (T →ₗ[k] M) :=
    TensorProduct.lift (LinearMap.lsmul k (T →ₗ[k] M) ∘ₗ b.coord 0)
  have hφ : ∀ x : TensorProduct k T (T →ₗ[k] M), t₀ ⊗ₜ[k] φ x = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t f =>
      simp only [φ, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply]
      rw [← TensorProduct.smul_tmul, ht]
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, hx, hy]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : φ x = 0 := hext _ _ (by
      rw [← hφ x, evalMor_hom_tmul] at hx
      simpa using hx)
    rw [← hφ x, h0, TensorProduct.tmul_zero]
  · intro m
    refine ⟨t₀ ⊗ₜ[k] b.constr k (fun _ => m), ?_⟩
    change b.constr k (fun _ => m) (b 0) = m
    rw [Module.Basis.constr_basis]
noncomputable def evalInv (T M : Rep.{u} k G) (hT : Module.finrank k T = 1) :
    M ⟶ T ⊗ homRep T M :=
  let e := LinearEquiv.ofBijective (evalMor T M).hom.toLinearMap (evalMor_bijective T M hT)
  Rep.ofHom ⟨e.symm.toLinearMap, fun g => by
    ext m
    apply e.injective
    change e (e.symm (M.ρ g m)) = (evalMor T M).hom ((T ⊗ homRep T M).ρ g (e.symm m))
    rw [LinearEquiv.apply_symm_apply, (evalMor T M).hom.isIntertwining]
    change M.ρ g m = M.ρ g (e (e.symm m))
    rw [LinearEquiv.apply_symm_apply]⟩
theorem evalInv_comp_evalMor (T M : Rep.{u} k G) (hT : Module.finrank k T = 1) :
    evalInv T M hT ≫ evalMor T M = 𝟙 M := by
  ext m
  exact (LinearEquiv.ofBijective (evalMor T M).hom.toLinearMap
    (evalMor_bijective T M hT)).apply_symm_apply m
theorem evalMor_comp_evalInv (T M : Rep.{u} k G) (hT : Module.finrank k T = 1) :
    evalMor T M ≫ evalInv T M hT = 𝟙 _ := by
  ext x
  exact (LinearEquiv.ofBijective (evalMor T M).hom.toLinearMap
    (evalMor_bijective T M hT)).symm_apply_apply x
end Eval
section Descent
variable {k G : Type u} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (P : OpenSubgroup G) [(P : Subgroup G).Normal] (T M : Rep.{u} k G)
  [IsDiscreteRep T] [IsDiscreteRep M]
  (hT : ∀ (g : (P : Subgroup G)) (t : T), T.ρ g t = t)
  (hM : ∀ (g : (P : Subgroup G)) (m : M), M.ρ g m = m)
omit [IsTopologicalGroup G] [CompactSpace G] [(P : Subgroup G).Normal] [IsDiscreteRep T]
  [IsDiscreteRep M] in
include hT hM in

theorem homRep_ρ_of_mem (g : (P : Subgroup G)) (f : homRep T M) : (homRep T M).ρ g f = f := by
  apply LinearMap.ext
  intro t
  change M.ρ g (f (T.ρ (g : G)⁻¹ t)) = f t
  rw [hM, show ((g : G)⁻¹) = ((g⁻¹ : (P : Subgroup G)) : G) from rfl, hT]
omit [CompactSpace G] [(P : Subgroup G).Normal] [IsDiscreteRep T] [IsDiscreteRep M] in
include hT hM in

theorem isDiscreteRep_homRep : IsDiscreteRep (homRep T M) :=
  ⟨fun f => Subgroup.isOpen_mono (H₁ := (P : Subgroup G))
    (fun g hg => homRep_ρ_of_mem P T M hT hM ⟨g, hg⟩ f) P.isOpen⟩
theorem bijective_nsmul_of_ne_zero {V : Type*} [AddCommGroup V] [Module k V] {m : ℕ}
    (hm : (m : k) ≠ 0) : Function.Bijective fun v : V => m • v := by
  have h : (fun v : V => m • v) = fun v => (m : k) • v := funext fun v => (Nat.cast_smul_eq_nsmul k m v).symm
  rw [h]
  refine ⟨fun v w hvw => ?_, fun v => ⟨(m : k)⁻¹ • v, by simp [smul_smul, mul_inv_cancel₀ hm]⟩⟩
  have := congrArg (fun x => (m : k)⁻¹ • x) hvw
  simpa [smul_smul, inv_mul_cancel₀ hm] using this
variable [Module.Finite k M] (hTr : Module.finrank k T = 1)
  (hP : ((P : Subgroup G).index : k) ≠ 0)
noncomputable def coprimeTwistEquiv (n : ℕ) :
    haveI := isDiscreteRep_homRep P T M hT hM
    cohomology M n ≃ₗ[k]
      ((cohomologyConjRep T (P : Subgroup G) n).tprod
        (quotientRep (P : Subgroup G) (homRep T M) (homRep_ρ_of_mem P T M hT hM))).invariants :=
  haveI := isDiscreteRep_homRep P T M hT hM
  haveI : Module.Finite k T := Module.finite_of_finrank_eq_succ hTr
  haveI : Module.Finite k (homRep T M) := inferInstanceAs (Module.Finite k (T →ₗ[k] M))
  (LinearEquiv.ofLinearMap (cohomologyMap (evalInv T M hTr) n).hom (cohomologyMap (evalMor T M) n).hom
      (by
        rw [← ModuleCat.hom_comp, ← cohomologyMap_comp, evalMor_comp_evalInv, cohomologyMap_id]
        rfl)
      (by
        rw [← ModuleCat.hom_comp, ← cohomologyMap_comp, evalInv_comp_evalMor, cohomologyMap_id]
        rfl)) ≪≫ₗ
    coprimeDescentEquiv P (T ⊗ homRep T M) (bijective_nsmul_of_ne_zero hP) n ≪≫ₗ
    (twistInvariantsEquiv (P : Subgroup G) T (homRep T M) (homRep_ρ_of_mem P T M hT hM) n).symm
end Descent
end GroundTheory.ProfCoh


