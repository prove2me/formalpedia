-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.ext_iff_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:33.349233+00:00
-- url     : https://prove2.me/submissions/f80f4d49-4182-4935-a9d5-c4081d0d12c2

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
attribute [local ext] NRR.Geometry.ConvexBody.ext

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution {K L : ConvexBody E} :
    K = L ↔ ∀ x : E, x ∈ (K : Set E) ↔ x ∈ (L : Set E) := by
  rw [ConvexBody.ext_iff, Set.ext_iff]
end NRR.Geometry.ConvexBody
