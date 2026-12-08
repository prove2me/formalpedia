-- Prove2me | Definitions.hex_0b.hex_4c.Def_Prove2MeAdjacencyNordhausGaddum
-- name    : Prove2MeAdjacencyNordhausGaddum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:54.046461+00:00
-- url     : https://prove2.me/theorems/0b4cfa22-5732-50f9-b452-e4bcb3b72d5c
-- title:
--   Abreu–Brondani–de Lima–Oliveira’s sharp adjacency Nordhaus–Gaddum bound — definitions
-- statement:
--   Real adjacency entries are zero or one. Eigenvalues are listed in nonincreasing order with multiplicity. Equality uses four parts of size n/4, with all edges between consecutive labels and all within distinct vertices of the endpoints.
-- source:
--   Abreu, Brondani, de Lima and Oliveira, Conjecture 17 and Proposition 16, https://pefmath.etf.bg.ac.rs/vol11num1/AADM-Vol11-No1-123-135.pdf#page=11

import Mathlib

namespace Prove2MeAdjacencyNordhausGaddum

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

theorem adjacencyHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjacency G).IsHermitian := by
  classical
  ext i j
  have h : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  simp [Matrix.conjTranspose_apply, adjacency, h]

noncomputable def secondLargest {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ℝ :=
  (adjacencyHermitian G).eigenvalues₀ ⟨1, by simpa using (show 1 < n by omega)⟩

noncomputable def target (n : ℕ) : ℝ := -1 + Real.sqrt ((n : ℝ)^2 / 2 - n + 1)

def BalancedPathBlowup {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ∣ n ∧ ∃ labels : Fin n → Fin 4, (∀ a, Nat.card {i // labels i = a} = n / 4) ∧
    ∀ i j, G.Adj i j ↔
      Nat.dist (labels i).val (labels j).val = 1 ∨
      (i ≠ j ∧ labels i = labels j ∧ (labels i = 0 ∨ labels i = 3))

end Prove2MeAdjacencyNordhausGaddum


