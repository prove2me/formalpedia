-- Prove2me | Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
-- name    : NRR_Geometry_ConvexBody_AffineOps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:57.811836+00:00
-- url     : https://prove2.me/theorems/18d4e75d-af2a-4ae4-8648-80d2dbe61aa6
-- title:
--   Affine Ops
-- statement:
--   Definitions and structural lemmas for Affine Ops, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/AffineOps.lean

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def translate (K : ConvexBody E) (v : E) : ConvexBody E where
  carrier := (fun x => v + x) '' (K : Set E)
  convex' := K.convex.translate v
  isCompact' := K.isCompact.image (continuous_const.add continuous_id)
  interior_nonempty' := by
    have h : (fun x => v + x) '' interior (K : Set E)
        = interior ((fun x => v + x) '' (K : Set E)) := by
      simpa using (Homeomorph.addLeft v).image_interior (K : Set E)
    rw [← h]
    exact K.interior_nonempty.image _
@[simp] theorem translate_carrier (K : ConvexBody E) (v : E) :
    (K.translate v : Set E) = (fun x => v + x) '' (K : Set E) := rfl
@[simp] theorem mem_translate (K : ConvexBody E) (v x : E) :
    x ∈ (K.translate v : Set E) ↔ x - v ∈ (K : Set E) := by
  rw [translate_carrier]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - v, hx, by abel_nf⟩
@[simp] theorem translate_zero (K : ConvexBody E) :
    K.translate 0 = K := by
  ext x
  rw [translate_carrier]
  simp
def scalePos (K : ConvexBody E) (r : ℝ) (hr : 0 < r) : ConvexBody E where
  carrier := (fun x => r • x) '' (K : Set E)
  convex' := by
    rw [Set.image_smul]; exact K.convex.smul r
  isCompact' := K.isCompact.image (continuous_const_smul r)
  interior_nonempty' := by
    have h : (fun x => r • x) '' interior (K : Set E)
        = interior ((fun x => r • x) '' (K : Set E)) := by
      simpa using (Homeomorph.smulOfNeZero r hr.ne').image_interior (K : Set E)
    rw [← h]
    exact K.interior_nonempty.image _
end ConvexBody
end NRR.Geometry


