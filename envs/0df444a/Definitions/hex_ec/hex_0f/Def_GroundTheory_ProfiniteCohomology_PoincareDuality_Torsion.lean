-- Prove2me | Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
-- name    : GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:35:13.527214+00:00
-- url     : https://prove2.me/theorems/ec0f15bb-698f-5f27-9780-7617b68aaf1e
-- title:
--   Torsion
-- statement:
--   Definitions and structural lemmas for Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_df.hex_ab.Thm_GroundTheory_ProfCoh_QZDual_addCharEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_7e.hex_b3.Thm_GroundTheory_ProfCoh_QZ_addCharEquiv_apply
import Theorems.hex_43.hex_1d.Thm_GroundTheory_ProfCoh_QZ_evalHom_apply
import Theorems.hex_02.hex_bb.Thm_GroundTheory_ProfCoh_QZ_mk_eq_zero_iff
import Theorems.hex_dc.hex_5b.Thm_GroundTheory_ProfCoh_QZ_mk_surjective
import Theorems.hex_ad.hex_eb.Thm_GroundTheory_ProfCoh_QZ_mk_zsmul
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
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
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZ.evalHom_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.addCharEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open Function
variable {n : ℕ}
variable (n) in

noncomputable def zmodToQZ : ZMod n →+ QZ :=
  ZMod.lift n ⟨zmultiplesHom QZ (QZ.mk (1 / n)), by
    rw [zmultiplesHom_apply, ← QZ.mk_zsmul, QZ.mk_eq_zero_iff]
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn]⟩
    · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      exact ⟨1, by rw [zsmul_eq_mul, Int.cast_natCast, mul_one_div, div_self hn', Int.cast_one]⟩⟩
theorem zmodToQZ_intCast (m : ℤ) : zmodToQZ n (m : ZMod n) = QZ.mk (m / n) := by
  rw [zmodToQZ, ZMod.lift_coe, zmultiplesHom_apply, ← QZ.mk_zsmul, zsmul_eq_mul, mul_one_div]
variable [NeZero n]
theorem zmodToQZ_injective : Injective (zmodToQZ n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  rw [zmodToQZ_intCast, QZ.mk_eq_zero_iff] at ha
  obtain ⟨z, hz⟩ := ha
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨z, ?_⟩
  have : (m : ℚ) = n * z := by
    rw [hz]
    field_simp
  exact_mod_cast this
theorem exists_zmodToQZ_eq {x : QZ} (hx : n • x = 0) : ∃ a : ZMod n, zmodToQZ n a = x := by
  obtain ⟨q, rfl⟩ := QZ.mk_surjective x
  have h : QZ.mk ((n : ℤ) • q) = 0 := by
    rw [QZ.mk_zsmul, natCast_zsmul, hx]
  obtain ⟨z, hz⟩ := (QZ.mk_eq_zero_iff _).1 h
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨(z : ZMod n), ?_⟩
  rw [zmodToQZ_intCast, hz, zsmul_eq_mul]
  congr 1
  push_cast
  field_simp
section Lift
variable {A : Type*} [AddCommGroup A]
noncomputable def zmodOfQZ (f : A →+ QZ) (hf : ∀ a, n • f a = 0) : A →+ ZMod n where
  toFun a := Classical.choose (exists_zmodToQZ_eq (hf a))
  map_zero' := zmodToQZ_injective (by
    rw [Classical.choose_spec (exists_zmodToQZ_eq (hf 0)), map_zero, map_zero])
  map_add' a b := zmodToQZ_injective (by
    rw [Classical.choose_spec (exists_zmodToQZ_eq (hf (a + b))), map_add, map_add,
      Classical.choose_spec (exists_zmodToQZ_eq (hf a)),
      Classical.choose_spec (exists_zmodToQZ_eq (hf b))])
end Lift
theorem comp_zmodToQZ_injective {A : Type*} [AddCommGroup A] :
    Injective fun χ : A →+ ZMod n => (zmodToQZ n).comp χ := fun _ _ h =>
  AddMonoidHom.ext fun a => zmodToQZ_injective (DFunLike.congr_fun h a)
instance finite_addMonoidHom_zmod {A : Type*} [AddCommGroup A] [Finite A] :
    Finite (A →+ ZMod n) :=
  Finite.of_injective _ comp_zmodToQZ_injective
end GroundTheory.ProfCoh


