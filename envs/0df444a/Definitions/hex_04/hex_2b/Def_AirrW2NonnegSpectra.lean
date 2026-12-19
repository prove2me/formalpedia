-- Prove2me | Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra
-- name    : AirrW2NonnegSpectra
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:32:26.733555+00:00
-- url     : https://prove2.me/theorems/042bfa9b-3fbc-578a-ad13-99c29eb0dfb2
-- title:
--   Nonnegative, Symmetric Nonnegative, and Bistochastic Matrices with Exact Characteristic Polynomial Spectrum
-- statement:
--   Mathlib definitions of entrywise nonnegative, symmetric nonnegative, and symmetric doubly stochastic real matrices, exact spectrum realization `HasSpectrum A lam` via `Matrix.charpoly`, the 5-eigenvalue ray $(3+t, 3, -2, -2, -2)$, and the even-order $2h$ family `evenSpec h s r`.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-0WWF1DB5KD98CRHC`](https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-0WWF1DB5KD98CRHC, https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-0WWF1DB5KD98CRHC)
  Algebraic Boundaries for Nonnegative, Symmetric, and Bistochastic Spectra (NIEP)
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AirrW2NonnegSpectra

open Matrix Polynomial Finset

/-- An entrywise nonnegative real `n × n` matrix. -/
def IsNonnegMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ A i j

/-- A symmetric entrywise nonnegative real `n × n` matrix. -/
def IsSymNonnegMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsNonnegMatrix A ∧ Aᵀ = A

/-- A symmetric doubly stochastic (bistochastic) real `n × n` matrix. -/
def IsSymBistochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSymNonnegMatrix A ∧ (∀ i : Fin n, ∑ j : Fin n, A i j = 1)

/-- Matrix `A` realizes the real spectrum `lam : Fin n → ℝ`, i.e.,
    `charpoly A = ∏ i, (X - C (lam i))`. -/
noncomputable def HasSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))

/-- The 5-eigenvalue ray `Λ(t) = (3 + t, 3, -2, -2, -2)`. -/
def ray5 (t : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 3 + t
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => -2
  | ⟨4, _⟩ => -2

/-- Explicit `5 × 5` block-diagonal symmetric nonnegative matrix realizing `(4, 3, -2, -2, -2)`
    (`t = 1`): `2(J_3 - I_3) ⊕ [[1/2, 5/2], [5/2, 1/2]]`. -/
noncomputable def witnessSymT1 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 2 | 0, 2 => 2
    | 1, 0 => 2 | 1, 2 => 2
    | 2, 0 => 2 | 2, 1 => 2
    | 3, 3 => 1 / 2 | 3, 4 => 5 / 2
    | 4, 3 => 5 / 2 | 4, 4 => 1 / 2
    | _, _ => 0

/-- The even-order `2h` spectrum `Γ(h, s, r) = (h + s - r - 1, h - s - 1, r - 1, -1, ..., -1)`. -/
def evenSpec (h : ℕ) (s r : ℝ) : Fin (2 * h) → ℝ :=
  fun i =>
    if i.val = 0 then (h : ℝ) + s - r - 1
    else if i.val = 1 then (h : ℝ) - s - 1
    else if i.val = 2 then r - 1
    else -1

end AirrW2NonnegSpectra


