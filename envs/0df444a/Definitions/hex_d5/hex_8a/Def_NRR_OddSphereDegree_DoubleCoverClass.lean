-- Prove2me | Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
-- name    : NRR_OddSphereDegree_DoubleCoverClass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:44:17.292505+00:00
-- url     : https://prove2.me/theorems/d58ab529-3f49-5d49-bce7-8e948acb1e00
-- title:
--   Double Cover Class
-- statement:
--   Definitions and structural lemmas for Double Cover Class, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_71.hex_47.Thm_SphereOddDegree_GradedCupPullback_pow_succ
import Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_82.hex_ae.Thm_SphereOddDegree_cochainCast_cast
import Theorems.hex_f5.hex_60.Thm_SphereOddDegree_cochainCast_zero
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d0.hex_96.Thm_SphereOddDegree_cupPowZMod2_succ
import Theorems.hex_4c.hex_9e.Thm_SphereOddDegree_cupPowZMod2_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_90.hex_41.Thm_SphereOddDegree_inducedOnRPFiberMap_coe
import Theorems.hex_2c.hex_6a.Thm_SphereOddDegree_inducedOnRP_bijOn_fiber
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_8e.hex_23.Thm_SphereOddDegree_projLiftPath_zero
import Theorems.hex_00.hex_b2.Thm_SphereOddDegree_projMonodromyEquiv_apply
import Theorems.hex_c3.hex_48.Thm_SphereOddDegree_projMonodromyHom_apply
import Theorems.hex_bd.hex_f6.Thm_SphereOddDegree_projMonodromy_symm_apply_left
import Theorems.hex_ff.hex_39.Thm_SphereOddDegree_projMonodromy_symm_apply_right
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_b9.hex_b7.Thm_SphereOddDegree_proj_fiber_finite
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_succ
attribute [local simp] SphereOddDegree.GradedCupPullback.pow_zero
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.cochainCast_cast
attribute [local simp] SphereOddDegree.cochainCast_zero
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.cupPowZMod2_succ
attribute [local simp] SphereOddDegree.cupPowZMod2_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.inducedOnRPFiberMap_coe
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.projLiftPath_zero
attribute [local simp] SphereOddDegree.projMonodromyEquiv_apply
attribute [local simp] SphereOddDegree.projMonodromyHom_apply
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_left
attribute [local simp] SphereOddDegree.projMonodromy_symm_apply_right
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
namespace SphereOddDegree
open CategoryTheory
noncomputable abbrev rpH1ZMod2 (n : ℕ) : ModuleCat.{0} (ZMod 2) := rpCohomology n 1
noncomputable abbrev rpDegreeOneCohomology (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  rpCohomology n 1
def intUnitsToZMod2 : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if u = 1 then (0 : ZMod 2) else 1)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with hu | hu <;>
      rcases Int.units_eq_one_or v with hv | hv <;>
      subst hu <;> subst hv <;> decide
@[simp] theorem intUnitsToZMod2_one : intUnitsToZMod2 1 = 1 := by decide
@[simp] theorem intUnitsToZMod2_neg_one :
    intUnitsToZMod2 (-1) = Multiplicative.ofAdd (1 : ZMod 2) := by decide
noncomputable def permToZMod2 {α : Type*} [Finite α] :
    Equiv.Perm α →* Multiplicative (ZMod 2) :=
  letI := Fintype.ofFinite α
  letI := Classical.decEq α
  intUnitsToZMod2.comp Equiv.Perm.sign
theorem intUnitsToZMod2_injective : Function.Injective intUnitsToZMod2 := by
  intro u v h
  rcases Int.units_eq_one_or u with hu | hu <;> rcases Int.units_eq_one_or v with hv | hv <;>
    subst hu <;> subst hv <;> first | rfl | (exfalso; revert h; decide)
theorem permToZMod2_injective {α : Type*} [Finite α] (h : Nat.card α = 2) :
    Function.Injective (permToZMod2 (α := α)) := by
  classical
  letI := Fintype.ofFinite α
  have hcard : Fintype.card α = 2 := by rw [← Nat.card_eq_fintype_card]; exact h
  have hsign : Function.Bijective (Equiv.Perm.sign (α := α)) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    have : Nontrivial α := by rw [← Fintype.one_lt_card_iff_nontrivial, hcard]; norm_num
    refine ⟨Equiv.Perm.sign_surjective α, ?_⟩
    rw [Fintype.card_perm, hcard]; decide
  show Function.Injective (intUnitsToZMod2 ∘ Equiv.Perm.sign)
  exact intUnitsToZMod2_injective.comp hsign.injective
noncomputable def permTwoMulEquivZMod2 {α : Type*} [Finite α] (h : Nat.card α = 2) :
    Equiv.Perm α ≃* Multiplicative (ZMod 2) := by
  classical
  letI := Fintype.ofFinite α
  refine MulEquiv.ofBijective (permToZMod2 (α := α)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨permToZMod2_injective h, ?_⟩
  rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, h]; decide
@[simp] theorem permTwoMulEquivZMod2_apply {α : Type*} [Finite α] (h : Nat.card α = 2)
    (p : Equiv.Perm α) : permTwoMulEquivZMod2 h p = permToZMod2 p := rfl
instance projFiberFinite (n : ℕ) (x : RP n) : Finite (proj n ⁻¹' {x}) :=
  (proj_fiber_finite x).to_subtype
noncomputable def classifyingHom (n : ℕ) (x : RP n) :
    FundamentalGroup (RP n) x →* Multiplicative (ZMod 2) :=
  permToZMod2.comp (projMonodromyHom n x)
theorem inducedOnRPFiberMap_bijective (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (q : RP n) : Function.Bijective (@inducedOnRPFiberMap n f hf q) := by
  refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
  · exact (inducedOnRP_bijOn_fiber f hf q).injOn x.2 y.2
      (by simpa using Subtype.ext_iff.mp hxy)
  · obtain ⟨z, hz, hfz⟩ := (inducedOnRP_bijOn_fiber f hf q).surjOn y.2
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using hfz)⟩
noncomputable def inducedOnRPFiberEquiv (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (q : RP n) : (proj n ⁻¹' {q}) ≃ (proj n ⁻¹' {inducedOnRP f hf q}) :=
  Equiv.ofBijective _ (inducedOnRPFiberMap_bijective n f hf q)
end SphereOddDegree


