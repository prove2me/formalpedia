-- Prove2me | Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
-- name    : GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:41:42.357603+00:00
-- url     : https://prove2.me/theorems/f4c5e482-dcae-4389-b5f0-cc28422e3a6f
-- title:
--   Local Powers
-- statement:
--   Definitions and structural lemmas for Local Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/LocalPowers.lean

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
section InfiniteSplit
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
end InfiniteSplit
section Kummer
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
instance finite_zpowers_quotient_unitsPow (y : Kˣ) :
    Finite (Subgroup.zpowers y ⧸ (unitsPow K n).subgroupOf (Subgroup.zpowers y)) := by
  have hle : (powMonoidHom n : Subgroup.zpowers y →* Subgroup.zpowers y).range ≤
      (unitsPow K n).subgroupOf (Subgroup.zpowers y) := by
    rintro _ ⟨x, rfl⟩
    rw [Subgroup.mem_subgroupOf]
    exact ⟨(x : Kˣ), rfl⟩
  have : Group.FG (Subgroup.zpowers y) := (Group.fg_iff_subgroup_fg _).2
    ⟨{y}, by rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]⟩
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (Subgroup.zpowers y) (NeZero.ne n)
  have := Subgroup.finiteIndex_of_le hle
  exact Subgroup.finite_quotient_of_finiteIndex
variable [HasEnoughRootsOfUnity K n] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
end Kummer
universe u
variable {K : Type u} [Field K] [NumberField K]
end
end GroundTheory.Global


