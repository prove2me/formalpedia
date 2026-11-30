-- Prove2me | Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
-- name    : NRR_OddSphereDegree_Covering
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:25:49.767326+00:00
-- url     : https://prove2.me/theorems/18a772ee-0c68-5b6f-894d-af735790c092
-- title:
--   Covering
-- statement:
--   Definitions and structural lemmas for Covering, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Covering.lean

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Mathlib.Topology.Covering.Quotient
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local simp] SphereOddDegree.proj_apply


set_option autoImplicit true
noncomputable section
namespace SphereOddDegree
abbrev DeckGroup : Type := Multiplicative (ZMod 2)
local instance antipodalSMul (n : ℕ) : SMul DeckGroup (Sphere n) where
  smul g x := if Multiplicative.toAdd g = 0 then x else -x
theorem antipodalSMul_def {n : ℕ} (g : DeckGroup) (x : Sphere n) :
    g • x = if Multiplicative.toAdd g = 0 then x else -x := rfl
theorem antipodalSMul_one {n : ℕ} (x : Sphere n) :
    (1 : DeckGroup) • x = x := by
  show (if Multiplicative.toAdd (1 : DeckGroup) = 0 then x else -x) = x
  rfl
local instance antipodalMulAction (n : ℕ) : MulAction DeckGroup (Sphere n) where
  one_smul := antipodalSMul_one
  mul_smul := by
    intro x y b
    fin_cases x <;> fin_cases y <;> simp +decide [antipodalSMul_def]
local instance antipodalContinuousConstSMul (n : ℕ) :
    ContinuousConstSMul DeckGroup (Sphere n) where
  continuous_const_smul := by
    intro g
    by_cases hg : Multiplicative.toAdd g = 0
    · have : (g • · : Sphere n → Sphere n) = id := by
        ext x
        simp [antipodalSMul_def, hg]
      rw [this]
      exact continuous_id
    · have : (g • · : Sphere n → Sphere n) = fun x => -x := by
        ext x
        simp [antipodalSMul_def, hg]
      rw [this]
      exact continuous_neg
local instance antipodalIsCancelSMul (n : ℕ) : IsCancelSMul DeckGroup (Sphere n) where
  left_cancel' := by
    intro a b c h
    fin_cases a <;> simp_all +decide
  right_cancel' := by
    intro a b c h
    fin_cases a <;> fin_cases b <;> simp_all +decide [antipodalSMul_def] <;>
      first
        | exact absurd h (ne_neg_of_mem_unit_sphere ℝ c)
        | exact absurd h.symm (ne_neg_of_mem_unit_sphere ℝ c)
end SphereOddDegree


