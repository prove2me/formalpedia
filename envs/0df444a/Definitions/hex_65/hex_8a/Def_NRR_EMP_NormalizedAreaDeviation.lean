-- Prove2me | Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
-- name    : NRR_EMP_NormalizedAreaDeviation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T00:11:09.587405+00:00
-- url     : https://prove2.me/theorems/658aef9f-4da4-52d1-a027-d7d0f0023ed6
-- title:
--   Normalized Area Deviation
-- statement:
--   Definitions and structural lemmas for Normalized Area Deviation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Theorems.hex_d9.hex_88.Thm_NRR_EMP_sum_areaDeviation_eq_zero
import Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
attribute [local simp] NRR.EMP.weightSum_zero


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
namespace EMP
abbrev NormalizedWeightSpace (n : ℕ) :=
  {w : Fin n → ℝ // EMP.WeightNormalized w}
namespace NormalizedWeightSpace
noncomputable def zero (n : ℕ) : EMP.NormalizedWeightSpace n :=
  ⟨fun _ => 0, EMP.weightSum_zero⟩
end NormalizedWeightSpace
noncomputable def normalizedAreaDeviation
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : EMP.NormalizedWeightSpace n) : EMP.NormalizedWeightSpace n :=
  ⟨EMP.areaDeviation K s w.1,
    EMP.sum_areaDeviation_eq_zero K s w.1 hn hs⟩
end EMP
end NRR


