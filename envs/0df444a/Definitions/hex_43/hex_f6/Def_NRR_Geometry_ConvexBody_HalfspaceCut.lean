-- Prove2me | Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
-- name    : NRR_Geometry_ConvexBody_HalfspaceCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:32:55.115646+00:00
-- url     : https://prove2.me/theorems/43f620c5-b99a-4717-a0a1-5f31426e6fb3
-- title:
--   Halfspace Cut
-- statement:
--   Definitions and structural lemmas for Halfspace Cut, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/HalfspaceCut.lean

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


set_option autoImplicit true
namespace NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def lowerClosedHalfspace (u : E) (t : ℝ) : Set E :=
  {x | inner ℝ u x ≤ t}
def upperClosedHalfspace (u : E) (t : ℝ) : Set E :=
  {x | t ≤ inner ℝ u x}
@[simp] theorem mem_lowerClosedHalfspace (u : E) (t : ℝ) (x : E) :
    x ∈ lowerClosedHalfspace u t ↔ inner ℝ u x ≤ t := Iff.rfl
@[simp] theorem mem_upperClosedHalfspace (u : E) (t : ℝ) (x : E) :
    x ∈ upperClosedHalfspace u t ↔ t ≤ inner ℝ u x := Iff.rfl
theorem lowerClosedHalfspace_convex (u : E) (t : ℝ) :
    Convex ℝ (lowerClosedHalfspace u t) := by
  intro x hx y hy a b ha hb hab
  simp only [lowerClosedHalfspace, Set.mem_ofPred_eq] at *
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have ht : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith
theorem upperClosedHalfspace_convex (u : E) (t : ℝ) :
    Convex ℝ (upperClosedHalfspace u t) := by
  intro x hx y hy a b ha hb hab
  simp only [upperClosedHalfspace, Set.mem_ofPred_eq] at *
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have ht : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith
theorem lowerClosedHalfspace_isClosed (u : E) (t : ℝ) :
    IsClosed (lowerClosedHalfspace u t) := by
  apply isClosed_le _ continuous_const
  fun_prop
theorem upperClosedHalfspace_isClosed (u : E) (t : ℝ) :
    IsClosed (upperClosedHalfspace u t) := by
  apply isClosed_le continuous_const
  fun_prop
namespace ConvexBody
theorem inter_lowerClosedHalfspace_isCompact
    (K : ConvexBody E) (u : E) (t : ℝ) :
    IsCompact ((K : Set E) ∩ lowerClosedHalfspace u t) :=
  K.isCompact.inter_right (lowerClosedHalfspace_isClosed u t)
theorem inter_upperClosedHalfspace_isCompact
    (K : ConvexBody E) (u : E) (t : ℝ) :
    IsCompact ((K : Set E) ∩ upperClosedHalfspace u t) :=
  K.isCompact.inter_right (upperClosedHalfspace_isClosed u t)
def cutLowerClosed
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ lowerClosedHalfspace u t)).Nonempty) :
    ConvexBody E where
  carrier := (K : Set E) ∩ lowerClosedHalfspace u t
  convex' := K.convex.inter (lowerClosedHalfspace_convex u t)
  isCompact' := K.inter_lowerClosedHalfspace_isCompact u t
  interior_nonempty' := hInt
def cutUpperClosed
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ upperClosedHalfspace u t)).Nonempty) :
    ConvexBody E where
  carrier := (K : Set E) ∩ upperClosedHalfspace u t
  convex' := K.convex.inter (upperClosedHalfspace_convex u t)
  isCompact' := K.inter_upperClosedHalfspace_isCompact u t
  interior_nonempty' := hInt
end ConvexBody
end NRR.Geometry


