-- Prove2me | Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
-- name    : NRR_EMP_WeightSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:11:26.662818+00:00
-- url     : https://prove2.me/theorems/b51c7124-f612-4abc-8250-ab067e7bb245
-- title:
--   Weight Space
-- statement:
--   Definitions and structural lemmas for Weight Space, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean

import Mathlib
set_option autoImplicit true
namespace NRR
variable {n : ℕ}
namespace EMP
noncomputable def weightSum (w : Fin n → ℝ) : ℝ :=
  ∑ i, w i
def WeightNormalized (w : Fin n → ℝ) : Prop :=
  EMP.weightSum w = 0
noncomputable def weightMean (w : Fin n → ℝ) : ℝ :=
  EMP.weightSum w / n
noncomputable def normalizeWeight (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w i - EMP.weightMean w
end EMP
end NRR


