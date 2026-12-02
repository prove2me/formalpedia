-- Prove2me | Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:56.642456+00:00
-- url     : https://prove2.me/theorems/00dcaebd-3289-5803-8168-7575d9278608
-- title:
--   Conj Action
-- statement:
--   Definitions and structural lemmas for Conj Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/ConjAction.lean

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_5c.hex_e8.Thm_GroundTheory_ProfCoh_cohomologyInnerConj_eq_id
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_55.hex_ff.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_congr
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
theorem cohomologyConj_one (n : ℕ) : cohomologyConj A N n 1 = 𝟙 _ :=
  cohomologyMapAlong_eq_id _ _ (by ext s; simp)
    (fun a => by change A.ρ 1 a = a; simp) n
theorem cohomologyConj_mul (n : ℕ) (g h : G) :
    cohomologyConj A N n (g * h) = cohomologyConj A N n h ≫ cohomologyConj A N n g := by
  rw [cohomologyConj, cohomologyConj, cohomologyConj, ← cohomologyMapAlong_comp]
  refine cohomologyMapAlong_congr _ _ _ _ ?_ (fun a => ?_) n
  · ext s
    simp only [GroundTheory.GroupCoh.coe_conjHom_apply, MonoidHom.coe_comp, Function.comp_apply]
    group
  · change A.ρ (g * h) a = A.ρ g (A.ρ h a)
    rw [map_mul]
    rfl
@[reassoc]
theorem cohomologyConj_naturality {B : Rep.{u} k G} [IsDiscreteRep B] (f : A ⟶ B) (n : ℕ) (g : G) :
    cohomologyMap ((Rep.resFunctor N.subtype).map f) n ≫ cohomologyConj B N n g =
      cohomologyConj A N n g ≫ cohomologyMap ((Rep.resFunctor N.subtype).map f) n := by
  rw [← cohomologyMapAlong_id_eq_cohomologyMap, cohomologyConj, cohomologyConj,
    ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
  refine cohomologyMapAlong_congr _ _ _ _ (by ext s; simp) (fun a => ?_) n
  exact (Rep.hom_comm_apply f g a).symm
noncomputable def conjShortComplexMor (S : ShortComplex (Rep.{u} k G)) (g : G) :
    (S.map (Rep.resFunctor N.subtype)).map (Rep.resFunctor (GroundTheory.GroupCoh.conjHom N g)) ⟶
      S.map (Rep.resFunctor N.subtype) where
  τ₁ := GroundTheory.GroupCoh.conjMor S.X₁ N g
  τ₂ := GroundTheory.GroupCoh.conjMor S.X₂ N g
  τ₃ := GroundTheory.GroupCoh.conjMor S.X₃ N g
  comm₁₂ := by
    ext a
    exact (Rep.hom_comm_apply S.f g a)
  comm₂₃ := by
    ext a
    exact (Rep.hom_comm_apply S.g g a)
@[reassoc]
theorem δ_comp_cohomologyConj {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] (hS : S.ShortExact) (i j : ℕ) (hij : i + 1 = j)
    (g : G) :
    δ (shortExact_map_res N hS) i j hij ≫ cohomologyConj S.X₁ N j g =
      cohomologyConj S.X₃ N i g ≫ δ (shortExact_map_res N hS) i j hij :=
  δ_comp_cohomologyMapAlong (GroundTheory.GroupCoh.conjHom N g) (continuous_conjHom N g)
    (conjShortComplexMor N S g) _ _ i j hij
section CompactSubgroup
variable [CompactSpace N]
theorem cohomologyConj_of_mem (n : ℕ) {m : G} (hm : m ∈ N) : cohomologyConj A N n m = 𝟙 _ := by
  rw [← cohomologyInnerConj_eq_id (Γ := N) n (Rep.res N.subtype A) ⟨m, hm⟩]
  exact cohomologyMapAlong_congr _ _ _ _ (by ext s; simp) (fun a => rfl) n
theorem cohomologyConj_eq_of_mk_eq (n : ℕ) {g h : G} (hgh : (g : G ⧸ N) = h) :
    cohomologyConj A N n g = cohomologyConj A N n h := by
  have hm : g⁻¹ * h ∈ N := QuotientGroup.eq.1 hgh
  have : h = g * (g⁻¹ * h) := by group
  rw [this, cohomologyConj_mul, cohomologyConj_of_mem A N n hm, Category.id_comp]
noncomputable def cohomologyConjRep (n : ℕ) :
    Representation k (G ⧸ N) (cohomology (Rep.res N.subtype A) n) where
  toFun q := (cohomologyConj A N n q.out).hom
  map_one' := by
    rw [cohomologyConj_eq_of_mk_eq A N n (h := 1) (by rw [QuotientGroup.out_eq']; rfl),
      cohomologyConj_one]
    rfl
  map_mul' q r := by
    rw [cohomologyConj_eq_of_mk_eq A N n (h := q.out * r.out)
      (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq',
        QuotientGroup.out_eq']), cohomologyConj_mul]
    rfl
end CompactSubgroup
section CompactGroup
variable [CompactSpace G]
end CompactGroup
end GroundTheory.ProfCoh


