-- Prove2me | Definitions.hex_ab.hex_3a.Def_MarkovScattering_ArchiveInterface_SpacetimeCycle_d6bf1f589b7e
-- name    : MarkovScattering_ArchiveInterface_SpacetimeCycle_d6bf1f589b7e
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T06:33:04.561234+00:00
-- url     : https://prove2.me/theorems/ab3a82c1-bf00-551f-ad3a-90855378858c
-- title:
--   Cycle Displacement
-- statement:
--   The displacement cocycle on the two edges. Its off-edge value has no effect on the tilted kernel because those entries vanish.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L118-L121

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
/-- The displacement cocycle on the two edges. Its off-edge value has no effect
on the tilted kernel because those entries vanish. -/
def cycleDisplacement (n : ℕ) (x y : ZMod n) : ℝ :=
  if y = x + 1 then 1 else -1
end
end MarkovScattering.Spacetime


