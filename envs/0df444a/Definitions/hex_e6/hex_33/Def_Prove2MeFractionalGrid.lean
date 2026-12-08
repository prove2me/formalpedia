-- Prove2me | Definitions.hex_e6.hex_33.Def_Prove2MeFractionalGrid
-- name    : Prove2MeFractionalGrid
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:50:16.693369+00:00
-- url     : https://prove2.me/theorems/e633f532-e76d-5956-9122-f3b9cd498868
-- title:
--   Exact fractional general position numbers of square grids — definitions
-- statement:
--   The grid joins vertices whose coordinatewise integer distance sum is one. The value is the supremum of total nonnegative vertex weight over assignments having weight sum at most two along every walk of length equal to the taxicab distance of its endpoints. The checkerboard value is the stated rational function of n and the cutoff.
-- source:
--   General position survey, arXiv:2501.19385v5, Theorem 5.37 and Conjecture 5.38, https://arxiv.org/html/2501.19385v5#S5.SS4

import Mathlib

namespace Prove2MeFractionalGrid

abbrev Vertex (n : ℕ) := Fin n × Fin n

def taxicab {n : ℕ} (x y : Vertex n) : ℕ :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val

def grid (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := taxicab x y = 1
  symm := ⟨by intro x y h; simpa [taxicab, Nat.dist_comm] using h⟩
  loopless := ⟨by intro x; simp [taxicab]⟩

noncomputable def fractional (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ w : Vertex n → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = r ∧
    ∀ u v (p : (grid n).Walk u v), p.length = taxicab u v →
      (p.support.map w).sum ≤ 2}

noncomputable def checkerboardValue (n s : ℕ) : ℝ :=
  ((n : ℝ)^2 + 1 - 2*(s : ℝ)^2) / ((n : ℝ)-s)

end Prove2MeFractionalGrid


