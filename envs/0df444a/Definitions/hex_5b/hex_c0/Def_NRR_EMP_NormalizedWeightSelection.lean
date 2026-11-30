-- Prove2me | Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
-- name    : NRR_EMP_NormalizedWeightSelection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:28:20.211367+00:00
-- url     : https://prove2.me/theorems/5bc0f8a7-85be-5ed0-9549-d17ee0d3436a
-- title:
--   Normalized Weight Selection
-- statement:
--   Definitions and structural lemmas for Normalized Weight Selection, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Theorems.hex_75.hex_af.Thm_NRR_EMP_exists_normalized_equalArea_weight

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
noncomputable def EMP.normalizedWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) : Fin n → ℝ :=
  (Classical.choice (EMP.exists_normalized_equalArea_weight K s hn hs)).val
end NRR


