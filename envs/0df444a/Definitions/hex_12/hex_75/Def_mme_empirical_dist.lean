-- Prove2me | Definitions.hex_12.hex_75.Def_mme_empirical_dist
-- name    : mme_empirical_dist
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-06-05T03:32:54.762313+00:00
-- url     : https://prove2.me/theorems/12754d2a-d584-45d3-b80a-4d85051cd3f1
-- statement:
--   The empirical distribution (symbol-count profile) of a finite string $\tau:\mathrm{Fin}\,N\to\alpha$.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
open BigOperators
universe u

/-- The empirical distribution of a string `τ : Fin N → α`: for each symbol `σ`, the count of positions carrying it. -/
noncomputable def empiricalDist {α : Type u} [DecidableEq α] {N : ℕ}
    (τ : Fin N → α) : α → ℕ :=
  fun σ => (Finset.univ.filter (fun k : Fin N => τ k = σ)).card


