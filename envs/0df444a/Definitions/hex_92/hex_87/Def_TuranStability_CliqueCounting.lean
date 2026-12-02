-- Prove2me | Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
-- name    : TuranStability_CliqueCounting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T10:46:14.798229+00:00
-- url     : https://prove2.me/theorems/9287c17d-2f25-55be-a1a4-e256e624e1a2
-- title:
--   Clique Counting
-- statement:
--   Definitions and structural lemmas for Clique Counting, from Juan Pablo Traverso Gianini (jtraverso/turan-stability; see pinned Apache-2.0 LICENSE and source headers)'s pinned Furedi's stability theorem and the Erdos-Simonovits stability theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean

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


