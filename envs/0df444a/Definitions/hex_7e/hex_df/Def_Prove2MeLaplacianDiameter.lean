-- Prove2me | Definitions.hex_7e.hex_df.Def_Prove2MeLaplacianDiameter
-- name    : Prove2MeLaplacianDiameter
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:53.372438+00:00
-- url     : https://prove2.me/theorems/7edfd898-ffb1-5f0e-a299-7178400e2b98
-- title:
--   Xu–Zhou’s full Laplacian spectral count by graph diameter — definitions
-- statement:
--   The combinatorial Laplacian is the degree diagonal minus the adjacency matrix. The count includes each eigenvalue according to its multiplicity, including interval endpoints.
-- source:
--   Leyou Xu and Bo Zhou, Diameter vs. Laplacian Eigenvalue Distribution, Conjecture 1.1, p. 775, https://journals.uwyo.edu/index.php/ela/article/download/8757/6821

import Mathlib

namespace Prove2MeLaplacianDiameter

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

noncomputable def countSpectrum {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℝ) : ℕ := by
  classical
  let ev := (laplacianHermitian G).eigenvalues₀
  exact (Finset.univ.filter fun j => ev j ∈ Set.Icc a b).card

end Prove2MeLaplacianDiameter


