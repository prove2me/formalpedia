-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.collectiveZBinaryFormula
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:19:06.64355+00:00
-- url     : https://prove2.me/submissions/8efe3105-bf80-4b9a-b744-16fb1fa44b7d

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Intake100.P95

/-- The Kronecker product of diagonal one-qubit matrices is diagonal. -/
theorem localRev_kronAll_diagonal {n : ℕ} (f : Fin n → Bool → ℂ) :
    QAlgorithms.kronAll (fun q => Matrix.diagonal (f q)) =
      Matrix.diagonal (fun b : QAlgorithms.Qubits n => ∏ q, f q (b q)) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ z q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- `Z` on wire `k` is diagonal with entry `-1` exactly where bit `k` is set. -/
theorem localRev_embeddedPauliZ {n : ℕ} (k : Fin n) :
    embeddedPauli k 2 = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      if b k then (-1 : ℂ) else 1) := by
  have : (fun l => if l = k then QAlgorithms.Papers.Independent.Information100.P10.pauli 2
      else (1 : Matrix Bool Bool ℂ)) =
      fun l => Matrix.diagonal (fun a : Bool => if l = k then (if a then (-1 : ℂ) else 1) else 1) := by
    funext l
    by_cases hl : l = k
    · simp [hl, QAlgorithms.Papers.Independent.Information100.P10.pauli, QAlgorithms.pauliZ]
    · simp [hl]
  unfold embeddedPauli
  rw [this, localRev_kronAll_diagonal]
  congr 1; funext b
  rw [Finset.prod_ite_eq' Finset.univ k]; simp

theorem solution {n : ℕ} (hn : 0 < n) :
    collectiveZ n = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      (1 / 2 : ℂ) * ∑ k : Fin n, if b k then (-1 : ℂ) else 1) ∧
    (∀ i : Fin (2 ^ n),
      collectiveZ n ((QAlgorithms.bitsEquivFin n).symm i) ((QAlgorithms.bitsEquivFin n).symm i) =
        (1 / 2 : ℂ) * ∑ k : Fin n,
          if ((QAlgorithms.bitsEquivFin n).symm i) k then (-1 : ℂ) else 1) := by
  have h1 : collectiveZ n = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      (1 / 2 : ℂ) * ∑ k : Fin n, if b k then (-1 : ℂ) else 1) := by
    unfold collectiveZ
    simp only [localRev_embeddedPauliZ]
    ext a b
    by_cases h : a = b
    · subst h; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]
  refine ⟨h1, fun i => ?_⟩
  rw [h1, Matrix.diagonal_apply_eq]
