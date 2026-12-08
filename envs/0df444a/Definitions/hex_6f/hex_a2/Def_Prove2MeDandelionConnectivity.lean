-- Prove2me | Definitions.hex_6f.hex_a2.Def_Prove2MeDandelionConnectivity
-- name    : Prove2MeDandelionConnectivity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:00:48.628564+00:00
-- url     : https://prove2.me/theorems/6fa2ab48-dca8-5173-9859-16358738011d
-- title:
--   Barrett–Evans–Hall–Kempton’s dandelion connectivity minimum — definitions
-- statement:
--   The hub is adjacent to every vertex other than itself and the stem tip. The intermediate stem vertex has degree two. The ordinary vertices have no internal edges in the canonical dandelion. Any edges among them are permitted in the generalized equality class.
-- source:
--   Barrett, Evans, Hall and Kempton, arXiv:2201.04225, Conjecture 2 and Lemma 4.2, https://arxiv.org/pdf/2201.04225

import Mathlib

namespace Prove2MeDandelionConnectivity

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, adjacency G i j

noncomputable def laplacian {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (degree G) - adjacency G

theorem laplacianHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (laplacian G).IsHermitian := by
  classical
  ext i j
  by_cases hEq : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, laplacian, adjacency, hEq, Ne.symm hEq, G.adj_comm j i]

noncomputable def algebraicConnectivity {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  (laplacianHermitian G).eigenvalues₀ ⟨n - 2, by simpa using (show n - 2 < n by omega)⟩

noncomputable def connectivitySum {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) : ℝ :=
  algebraicConnectivity hn G + algebraicConnectivity hn Gᶜ

def dandelion (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val = 2 ∧ j.val ≠ 0) ∨ (j.val = 2 ∧ i.val ≠ 0) ∨
    (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  symm := ⟨by
    intro i j h
    have hne : j ≠ i := Ne.symm h.1
    exact ⟨hne, by tauto⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

def GeneralizedDandelion {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ l w h : Fin n, l ≠ w ∧ l ≠ h ∧ w ≠ h ∧ ∀ x : Fin n,
    (G.Adj l x ↔ x = w) ∧ (G.Adj w x ↔ x = l ∨ x = h) ∧
    (G.Adj h x ↔ x ≠ h ∧ x ≠ l)

end Prove2MeDandelionConnectivity


