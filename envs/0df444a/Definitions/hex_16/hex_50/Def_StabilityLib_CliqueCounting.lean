-- Prove2me | Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
-- name    : StabilityLib_CliqueCounting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:58:05.058184+00:00
-- url     : https://prove2.me/theorems/16501127-aa7e-4370-8d2d-6665c9c670de
-- title:
--   Clique Counting
-- statement:
--   Definitions and structural lemmas for Clique Counting, from Juan Pablo Traverso Gianini (jtraverso/graph-removal-lemma; see pinned Apache-2.0 LICENSE and source headers)'s pinned The graph removal lemma for every fixed graph in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
def CountingStatement (r : ℕ) : Prop :=
  ∀ (s : Fin r → Finset α) (η d : ℝ), 0 < η → η ≤ 1 → 0 < d → 2 * r * η ≤ d ^ (r - 1) →
    (∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) →
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)}
end CliqueCounting


