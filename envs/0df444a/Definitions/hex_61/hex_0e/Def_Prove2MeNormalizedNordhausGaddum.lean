-- Prove2me | Definitions.hex_61.hex_0e.Def_Prove2MeNormalizedNordhausGaddum
-- name    : Prove2MeNormalizedNordhausGaddum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:17.985886+00:00
-- url     : https://prove2.me/theorems/610ef98d-8c71-5c7e-ba90-0dc87d29ec76
-- title:
--   Kempton–Zaitzeff–Muthuprakash normalized Laplacian complement gap — definitions
-- statement:
--   The normalized Laplacian is D⁻¹ᐟ²(D−A)D⁻¹ᐟ² with zero inverse square root at isolated vertices. The eigenvalue is second from the bottom with multiplicity.
-- source:
--   Kempton, Zaitzeff and Muthuprakash, arXiv:2606.12751v1, Conjecture 2, https://arxiv.org/html/2606.12751v1#S4.SS2

import Mathlib

namespace Prove2MeNormalizedNordhausGaddum

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, adjacency G i j

noncomputable def normalizedLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (Real.sqrt (degree G i))⁻¹ *
    (Matrix.diagonal (degree G) i j - adjacency G i j) * (Real.sqrt (degree G j))⁻¹

theorem normalizedHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (normalizedLaplacian G).IsHermitian := by
  classical
  ext i j
  have h : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  by_cases hEq : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · have hNe : j ≠ i := Ne.symm hEq
    simp [Matrix.conjTranspose_apply, normalizedLaplacian,
      hEq, hNe]
    have adj : adjacency G j i = adjacency G i j := by simp [adjacency, h]
    rw [adj]
    ring

noncomputable def connectivity {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ℝ :=
  (normalizedHermitian G).eigenvalues₀ ⟨n - 2, by simpa using (show n - 2 < n by omega)⟩

end Prove2MeNormalizedNordhausGaddum


