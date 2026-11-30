-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:32:59.472053+00:00
-- url     : https://prove2.me/submissions/9cde17bc-9594-4581-8681-9980f013694e

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution {K L : ConvexBody E} (h : (K : Set E) = (L : Set E)) : K = L := by
  cases K; cases L; congr
end NRR.Geometry.ConvexBody
