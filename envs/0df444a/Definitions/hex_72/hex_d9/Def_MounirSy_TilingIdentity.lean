-- Prove2me | Definitions.hex_72.hex_d9.Def_MounirSy_TilingIdentity
-- name    : MounirSy_TilingIdentity
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:24:44.37349+00:00
-- url     : https://prove2.me/theorems/72d93d74-9b8c-5a1e-905c-5278392ecd2c
-- title:
--   Fault-free L-tetromino tilings of a four-row rectangle
-- statement:
--   The function tilingCount counts coverings by L-tetrominoes with no vertical fault in a four-row rectangle with $2n$ columns. The tiling model is adapted from Open Math Agents under Apache 2.0, with attribution in the Lean source.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/008-tiling-bridge/TilingBridge.lean#L37-L65

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/008-tiling-bridge/TilingBridge.lean
-- Adapted from Open Math Agents, Apache-2.0, https://github.com/lefttosolve2/open-math-agents/pull/79615
-- Statement by @blakestone-x, conditional proof by @nnkostov. Mounir Sy supplied the array proof and equivalence.


import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace OMA.S_oeis_a084481

abbrev TileCell (n : ℕ) := Fin 4 × Fin (2 * n)
end OMA.S_oeis_a084481

namespace OMA.S_oeis_a084481

abbrev LatticePoint := ℤ × ℤ
end OMA.S_oeis_a084481

namespace OMA.S_oeis_a084481

/-- The directions of the long and short arms are perpendicular coordinate units. -/
def perpendicularUnits (u v : LatticePoint) : Prop :=
  ((u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = -1)) ∧
   (v.2 = 0 ∧ (v.1 = 1 ∨ v.1 = -1))) ∨
  ((u.2 = 0 ∧ (u.1 = 1 ∨ u.1 = -1)) ∧
   (v.1 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)))
end OMA.S_oeis_a084481

namespace OMA.S_oeis_a084481

/-- The set of four lattice cells of an L, allowing every rotation and reflection. -/
def isLTile {n : ℕ} (t : Finset (TileCell n)) : Prop :=
  ∃ (c u v : LatticePoint), perpendicularUnits u v ∧
    t.image (fun a => ((a.1.val : ℤ), (a.2.val : ℤ))) =
      {c, (c.1 + u.1, c.2 + u.2), (c.1 + 2*u.1, c.2 + 2*u.2),
          (c.1 + v.1, c.2 + v.2)}
end OMA.S_oeis_a084481

namespace OMA.S_oeis_a084481

/-- Every cell is covered exactly once, and every interior vertical cut crosses a tile. -/
def faultFreeTiling {n : ℕ} (tiles : Finset (Finset (TileCell n))) : Prop :=
  (∀ t ∈ tiles, isLTile t) ∧
  (∀ c : TileCell n, ∃! t : Finset (TileCell n), t ∈ tiles ∧ c ∈ t) ∧
  (∀ k : ℕ, 0 < k → k < 2*n →
    ∃ t ∈ tiles, (∃ a ∈ t, a.2.val < k) ∧ (∃ b ∈ t, k ≤ b.2.val))
end OMA.S_oeis_a084481

namespace OMA.S_oeis_a084481

noncomputable def tilingCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (@faultFreeTiling n)).card
end OMA.S_oeis_a084481

end


