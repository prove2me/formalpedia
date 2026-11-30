-- Prove2me | Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
-- name    : NRR_OddSphereDegree_RPnLowDimensional
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:56:14.441339+00:00
-- url     : https://prove2.me/theorems/e819de92-82f4-4549-801c-129b6899f75c
-- title:
--   RPn Low Dimensional
-- statement:
--   Definitions and structural lemmas for RPn Low Dimensional, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnLowDimensional.lean

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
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
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
theorem sphere_zero_eq_or_neg (x y : Sphere 0) : x = y ∨ x = -y := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  simp_all +decide
  rw [mem_sphere_zero_iff_norm] at hx hy
  norm_num [EuclideanSpace.norm_eq] at hx hy
  simp_all +decide [Fin.eq_zero, Subtype.ext_iff]
  cases hx <;> cases hy <;> simp_all +decide
  · exact Or.inl (by ext i; fin_cases i; aesop)
  · exact Or.inr (by ext i; fin_cases i; aesop)
  · exact Or.inr (by ext i; fin_cases i; aesop)
  · exact Or.inl (by ext i; fin_cases i; aesop)
instance : Subsingleton (RP 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := RP.exists_rep a
  obtain ⟨y, rfl⟩ := RP.exists_rep b
  simp +decide
  exact sphere_zero_eq_or_neg x y
instance : Nonempty (RP 0) :=
  ⟨proj 0 ⟨EuclideanSpace.single 0 1, by norm_num [EuclideanSpace.norm_eq]⟩⟩
end SphereOddDegree


