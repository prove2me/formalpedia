-- Prove2me | Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
-- name    : LangtonsAnt_Chains
-- status  : Definition
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:14:03.40631+00:00
-- url     : https://prove2.me/theorems/293ba2a8-61cb-5c1e-a2e1-4841b6455683
-- title:
--   Langton's ant — Chains definitions
-- statement:
--   Foundational Lean 4 definitions, data structures, typeclass instances, and immediate structural lemmas from module `LangtonsAnt/Chains.lean` of the three-black-cells Langton's ant formalization.
--
--   **Scope.** Contact-chain trees (`Closed`, `Good`) and the exact reduction of the Highway Conjecture and $k$-black-cell cases to chain closure.
--
--   **Formalization Note.** Uploaded as an importable `Definitions` bundle (`Definitions.Def_LangtonsAnt_Chains`) with zero `sorry` and zero `native_decide`.
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Chains.lean

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry

/-
Contact chains, and the reduction of the highway conjecture to them
(`proofs/langtons_ant/highway_conjecture_attempt_3.md`, Section 3.1, Proposition 3.1).

Put the ant at the origin, heading north, on a grid with finitely many black cells. A black cell on
which the ant never stands does not matter, and a black cell matters only from the time at which the
ant first stands on it ("first contact", `Agree.run` of `HighwayLemma.lean`). So the cells can be
taken in the order in which the ant meets them. A *contact chain* is a sequence of distinct cells
`z₁, …, z_k` such that the ant of the grid with the black cells `z₁, …, z_{j-1}` stands on `z_j`, for
the first time at a time `t_j`, and `t₁ < t₂ < … < t_k`.

* `contact_chain`: for every finite list `A` of cells there is a contact chain of cells of `A`, with
  at most as many cells, whose ant is at all times where the ant of `A` is.
* `good_of_chains`: if every contact chain of at most `m` cells reaches the highway, so does every
  grid with at most `m` black cells. This is Proposition 3.1 of the note.
* `atMostBlack_iff_chains`, `highwayConjecture_iff_chains`: the same for the ant on any cell with any
  heading, as an equivalence; the second is the statement for all finite grids at once, which is
  the highway conjecture (Claim C). Nothing here proves the conjecture: the theorems say which
  states it is about.
* `three_cells_of_chains`, `at_most_three_black_cells`: the case of three cells written out. If the
  three checks of the theorem for two cells succeed (`TwoCells.lean`), and if the grid with the
  black cells `a`, `b`, `c` reaches the highway for every contact chain `(a, b, c)`, then every grid
  with at most three black cells reaches the highway. This is the reduction of
  `two_black_cells.md`, Section 6.1, one level higher; what a proof for three cells has to cover
  are the contact chains of three cells, and nothing else.

In `Chain ζ T` the list `ζ` has the cell that was met last at its head. A state depends on the
members of its list only (`ofCells_congr`), so the order is a convention.

The theorems of this file depend on the three standard axioms or on fewer.
-/

namespace LangtonsAnt

/-! ### Lists of black cells -/

/-! ### Contact chains -/

/-- `Chain ζ T`: the cells of `ζ`, from the last entry of the list to the first, form a contact
chain, and every contact happens before the time `T`. The ant of the grid with the black cells of
the tail stands on the head for the first time at a time `t`, which is not before the contacts of
the tail; then `T = t + 1`. -/
inductive Chain : List Cell → Nat → Prop
  | nil : Chain [] 0
  | cons {ζ : List Cell} {T : Nat} (z : Cell) (t : Nat) :
      Chain ζ T → T ≤ t → z ∉ ζ → (run t (ofCells ζ)).pos = z →
      (∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) → Chain (z :: ζ) (t + 1)

/-! ### Any starting cell and any heading

`AtMostBlack m σ` (`Statement.lean`): the black cells of the grid are the entries of a list of
length at most `m`. -/

/-! ### Three cells -/

end LangtonsAnt


