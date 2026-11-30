-- Prove2me | Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
-- name    : NRR_EMP_AreaVectorTarget
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:59:41.060241+00:00
-- url     : https://prove2.me/theorems/59ad19a1-1f0e-5dbb-b623-dbf009f879fe
-- title:
--   Area Vector Target
-- statement:
--   Definitions and structural lemmas for Area Vector Target, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
namespace EMP
noncomputable def equalAreaTarget
    (K : Geometry.ConvexBody Plane) (n : ℕ) : Fin n → ℝ :=
  fun _ => K.area / n
noncomputable def areaDeviation
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => EMP.areaVec K s w i - EMP.equalAreaTarget K n i
end EMP
end NRR


