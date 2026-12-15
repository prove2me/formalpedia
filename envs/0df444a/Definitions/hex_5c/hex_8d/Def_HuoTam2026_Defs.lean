-- Prove2me | Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
-- name    : HuoTam2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:42:22.908691+00:00
-- url     : https://prove2.me/theorems/5c8d24f5-7ae0-5c62-8fe8-e934e1c2ebcd
-- title:
--   Strict contractions, singular values, Phi, W, S, V, R, L and the gap terms J, T, D, E, F, G, A_l
-- statement:
--   For complex n x n matrices: IsStrictContraction X means I - X*X is positive definite (operator norm < 1); singVal X k is the square root of the k-th eigenvalue of X*X; absMat, posPart, negPart come from the spectral theorem; harnackF t = log((1+t)/(1-t)); Phi X = sum_k harnackF(sigma_k). For weights w and inputs Z: W, S, S' = sum w Z Z*, V = S - W*W, R = det(I-S)/|det(I-W)|^2, L = sum w Phi(Z_i), Delta = L - log R, J = L - Phi(W), T(X), qSim = B^{-1} V (similar to Q), detIQ = det(I-Q), D = -log det(I-Q), E = tr Q, F, G = ||Im W||_F^2, d_l, A_l, and the structure WeightedFamily (positive weights, sum 1, strict contractions).
-- source:
--   J. Huo and T.-Y. Tam, On the Lin-Zhang Conjecture, arXiv:2612.21393 (2026), Sections 1 to 4

import Mathlib

/-!
# Definitions for Huo and Tam (2026), "On the Lin–Zhang Conjecture" (arXiv:2612.21393)

All matrices are complex `n × n` matrices indexed by a finite type `n`. A weighted family is
`w : Fin m → ℝ` (positive, summing to 1) together with `Z : Fin m → Matrix n n ℂ`.

Conventions (paper notation in brackets):
* `IsStrictContraction X` [‖X‖ < 1 in operator norm] is stated as `I - XᴴX ≻ 0`, which is
  equivalent: ‖X‖² is the largest eigenvalue of `XᴴX`.
* `singVal X k` [σ_k(X)] is the square root of the `k`-th eigenvalue of `XᴴX`
  (singular values with multiplicity, in Mathlib's eigenvalue order).
* `absMat X` [|X| = (XᴴX)^{1/2}] is `U diag(σ) Uᴴ` with `U` the eigenvector unitary of `XᴴX`.
* `qSim w Z` is `B⁻¹V`. The paper uses `Q = B^{-1/2} V B^{-1/2}`; the two are similar, so
  `det (I - Q) = det (I - B⁻¹V)` and `tr Q^ℓ = tr (B⁻¹V)^ℓ`. Only these are used.
-/

open Matrix
open scoped ComplexOrder

namespace HuoTam2026

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Strict contraction: `I - XᴴX` is positive definite (equivalently `‖X‖ < 1`). -/
def IsStrictContraction (X : Matrix n n ℂ) : Prop := (1 - Xᴴ * X).PosDef

/-- Singular values `σ_k(X) = √(λ_k(XᴴX))`, with multiplicity. -/
noncomputable def singVal (X : Matrix n n ℂ) (k : n) : ℝ :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues k)

/-- `|X| = (XᴴX)^{1/2}`, built from the spectral decomposition of `XᴴX`. -/
noncomputable def absMat (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ (isHermitian_conjTranspose_mul_self X).eigenvectorUnitary
    (diagonal fun k => (singVal X k : ℂ))

/-- Positive part `H₊ = (|H| + H)/2` of a Hermitian matrix, via its spectral decomposition. -/
noncomputable def posPart {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (diagonal fun k => ((max (hH.eigenvalues k) 0 : ℝ) : ℂ))

/-- Negative part `H₋ = (|H| - H)/2` of a Hermitian matrix. -/
noncomputable def negPart {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (diagonal fun k => ((max (-hH.eigenvalues k) 0 : ℝ) : ℂ))

/-- `f(t) = log((1 + t)/(1 - t))`. -/
noncomputable def harnackF (t : ℝ) : ℝ := Real.log ((1 + t) / (1 - t))

/-- `Φ(X) = Σ_k f(σ_k(X)) = log (det (I + |X|) / det (I - |X|))`. -/
noncomputable def Phi (X : Matrix n n ℂ) : ℝ := ∑ k, harnackF (singVal X k)

/-- Real part `Re X = (X + Xᴴ)/2`. -/
noncomputable def rePart (X : Matrix n n ℂ) : Matrix n n ℂ := (2 : ℂ)⁻¹ • (X + Xᴴ)

/-- Imaginary part `Im X = (X - Xᴴ)/(2i)`. -/
noncomputable def imPart (X : Matrix n n ℂ) : Matrix n n ℂ := (2 * Complex.I)⁻¹ • (X - Xᴴ)

/-- Squared Frobenius norm `‖A‖_F² = tr (AᴴA)`. -/
noncomputable def frobSq (A : Matrix n n ℂ) : ℝ := (trace (Aᴴ * A)).re

/-- `tr |X|^ℓ = Σ_k σ_k(X)^ℓ = ‖X‖_ℓ^ℓ`. -/
noncomputable def traceAbsPow (X : Matrix n n ℂ) (ℓ : ℕ) : ℝ := ∑ k, singVal X k ^ ℓ

/-- `d_ℓ(X) = tr |X|^ℓ - Re tr X^ℓ`. -/
noncomputable def dEll (ℓ : ℕ) (X : Matrix n n ℂ) : ℝ :=
  traceAbsPow X ℓ - (trace (X ^ ℓ)).re

/-- One-matrix Harnack quotient `det (I - XᴴX) / |det (I - X)|²`. -/
noncomputable def harnackQuot (X : Matrix n n ℂ) : ℝ :=
  (det (1 - Xᴴ * X)).re / Complex.normSq (det (1 - X))

/-- One-matrix Harnack gap `T(X) = Φ(X) - log (det (I - XᴴX)/|det (I - X)|²)`. -/
noncomputable def harnackGap (X : Matrix n n ℂ) : ℝ := Phi X - Real.log (harnackQuot X)

variable {m : ℕ}

/-- `W = Σ_i w_i Z_i`. -/
noncomputable def wMean (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, (w i : ℂ) • Z i

/-- `S = Σ_i w_i Z_iᴴ Z_i`. -/
noncomputable def wSecond (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, (w i : ℂ) • ((Z i)ᴴ * Z i)

/-- `S' = Σ_i w_i Z_i Z_iᴴ` (Corollary 2.2). -/
noncomputable def wSecondAdj (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, (w i : ℂ) • (Z i * (Z i)ᴴ)

/-- `V = S - WᴴW`. -/
noncomputable def variance (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : Matrix n n ℂ :=
  wSecond w Z - (wMean w Z)ᴴ * wMean w Z

/-- `R = det (I - S) / |det (I - W)|²`. -/
noncomputable def ratioR (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  (det (1 - wSecond w Z)).re / Complex.normSq (det (1 - wMean w Z))

/-- `L = Σ_i w_i Φ(Z_i)`. -/
noncomputable def avgPhi (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  ∑ i, w i * Phi (Z i)

/-- Logarithmic gap `Δ = L - log R`. -/
noncomputable def logGap (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  avgPhi w Z - Real.log (ratioR w Z)

/-- Jensen gap `J = L - Φ(W)`. -/
noncomputable def jensenGap (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  avgPhi w Z - Phi (wMean w Z)

/-- `B⁻¹V` with `B = I - WᴴW`; similar to the paper's `Q = B^{-1/2} V B^{-1/2}`. -/
noncomputable def qSim (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - (wMean w Z)ᴴ * wMean w Z)⁻¹ * variance w Z

/-- `det (I - Q)` (as a real number). -/
noncomputable def detIQ (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  (det (1 - qSim w Z)).re

/-- Determinant gap `D = -log det (I - Q)`. -/
noncomputable def detGap (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  -Real.log (detIQ w Z)

/-- `E = tr Q`. -/
noncomputable def termE (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  (trace (qSim w Z)).re

/-- `F = Σ_i w_i (tr |Z_i| - Re tr Z_i)`. -/
noncomputable def termF (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  ∑ i, w i * (traceAbsPow (Z i) 1 - (trace (Z i)).re)

/-- `G = ‖Im W‖_F²`. -/
noncomputable def termG (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  frobSq (imPart (wMean w Z))

/-- `A_ℓ = Σ_i w_i tr |Z_i|^ℓ - Re tr W^ℓ`. -/
noncomputable def termA (ℓ : ℕ) (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : ℝ :=
  ∑ i, w i * traceAbsPow (Z i) ℓ - (trace (wMean w Z ^ ℓ)).re

/-- Standing hypotheses: positive weights summing to 1, all inputs strict contractions. -/
structure WeightedFamily (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) : Prop where
  pos : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  contr : ∀ i, IsStrictContraction (Z i)

end HuoTam2026


