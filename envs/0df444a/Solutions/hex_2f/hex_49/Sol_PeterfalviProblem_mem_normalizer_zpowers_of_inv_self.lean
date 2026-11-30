-- Prove2me | solution 1 for PeterfalviProblem.mem_normalizer_zpowers_of_inv_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:02.105191+00:00
-- url     : https://prove2.me/submissions/1a11a655-4a36-4add-8300-1dc8e6100d2b

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_5d.hex_cb.Thm_PeterfalviProblem_mem_normalizer_of_inv_self
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
namespace PeterfalviProblem
theorem _root_.solution {G : Type*} [Group G] {x g : G} (hx : x⁻¹ = x)
    (h : x * g * x⁻¹ ∈ Subgroup.zpowers g) :
    x ∈ Subgroup.normalizer ((Subgroup.zpowers g : Subgroup G) : Set G) := by
  refine mem_normalizer_of_inv_self hx ?_
  rintro n ⟨k, rfl⟩
  have hconj : x * g ^ k * x⁻¹ = (x * g * x⁻¹) ^ k := by
    simp
  rw [hconj]
  exact Subgroup.zpow_mem _ h k
end PeterfalviProblem
