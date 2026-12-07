-- Prove2me | Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic
-- name    : AdiabaticQPE_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:45.722501+00:00
-- url     : https://prove2.me/theorems/3a144164-3792-5260-a845-a219e504ea5d
-- title:
--   Spectral norm, propagators, weights $M_n$, ground-state projector of a $2\times2$ Hermitian matrix
-- statement:
--   Conventions shared by every statement of the mission.
--
--   1. The **spectral norm** $\|X\|$ of a square complex matrix is its operator norm on $\mathbb C^n$ with the Euclidean norm; $\|v\|=(\sum_i|v_i|^2)^{1/2}$ for vectors.
--   2. A **propagator** of a time-dependent Hamiltonian $H(t)$ on $[0,T]$ is a matrix function $U$ with $U(0)=I$ and
--   $$
--   i\,\frac{d}{dt}U(t)=H(t)\,U(t),\qquad 0\le t\le T,
--   $$
--   derivatives one-sided at the ends of $[0,T]$ (units with $\hbar=1$).
--   3. For $q>1$ the **Denjoy–Carleman weights** are
--   $$
--   M_n=n!\,[\log(n+e)]^{qn},\qquad n\ge0,
--   $$
--   with the natural logarithm (Eq. (21)).
--   4. For a Hermitian $2\times2$ matrix $K$ with eigenvalues $t\pm r$, $t=(K_{00}+K_{11})/2$, $r=\sqrt{|(K_{00}-K_{11})/2|^2+|K_{01}|^2}$, the **ground-state projector** is $P=\tfrac12\big(I-(K-tI)/r\big)$ when $r>0$, the orthogonal projector onto the eigenspace of the lower eigenvalue $t-r$; the gap is $2r$.
--   5. For $\Theta$ continuous and strictly increasing on $[0,1]$, $\Theta^{-1}(y)$ is the point $s\in[0,1]$ with $\Theta(s)=y$, written as $\sup\{s\in[0,1]:\Theta(s)\le y\}$.
--
--   **Formalization Note** Derivatives of matrix-valued functions are taken entrywise, within the interval of definition. The ground-state projector is used only where the gap is positive.
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Appendix conventions and Eq. (21), p. 7; Eq. (35), p. 9

import Mathlib

open scoped ContDiff

namespace AdiabaticQPE

/-!
# Analytic conventions of the mission

Schmidhuber and Lloyd, *Adiabatic Quantum Phase Estimation*, arXiv:2605.22770v1,
Appendix "Proof overview and conventions", Eq. (21), p. 7; Schrödinger equation (35), p. 9.

* `specNorm X` — the spectral (ℓ²-operator) norm of a square complex matrix.
* `vecNorm v` — the Euclidean norm of a complex vector.
* `IsPropagator H U T` — `U` solves `i dU/dt = H(t) U(t)` on `[0, T]` with `U(0) = I`
  (physical convention, ħ = 1), derivatives one-sided at the ends of `[0, T]`.
* `MatContDiffOn X s`, `matIterDerivWithin k X s z` — smoothness and `k`-th derivative of a
  matrix-valued function of one real variable, taken entrywise within `s`.
* `Mw q n = n! · (log (n + e))^(q n)` — the Denjoy–Carleman weights (21).
* `halfGap2 K`, `groundProj2 K` — for a Hermitian `2 × 2` matrix with eigenvalues `t ± r`,
  `r = halfGap2 K` and `groundProj2 K` is the orthogonal projector onto the eigenspace of the
  lower eigenvalue `t − r` (the instantaneous ground-state projector), when `r > 0`.
* `invOnUnit Θ y` — the point `s ∈ [0, 1]` with `Θ s = y`, for `Θ` continuous and strictly
  increasing on `[0, 1]` and `y ∈ [Θ 0, Θ 1]`.
-/

/-- **Spectral norm.** `specNorm X = ‖X‖`, the operator norm of `X` acting on the Euclidean space
`ℂⁿ` (largest singular value). All operator norms of the paper are spectral norms (p. 7). -/
noncomputable def specNorm {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X‖

/-- **Euclidean norm of a vector** `‖v‖ = (∑ᵢ |vᵢ|²)^{1/2}`. -/
noncomputable def vecNorm {n : Type} [Fintype n] (v : n → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (v i))

/-- **Propagator.** `U` solves the Schrödinger equation `i (d/dt) U(t) = H(t) U(t)` on `[0, T]`
with `U(0) = I`; the derivative is taken entrywise and within `[0, T]` (one-sided at the ends). -/
def IsPropagator {n : Type} [Fintype n] [DecidableEq n] (H U : ℝ → Matrix n n ℂ) (T : ℝ) : Prop :=
  U 0 = 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i j,
    HasDerivWithinAt (fun τ => U τ i j) (-Complex.I * (H t * U t) i j) (Set.Icc (0 : ℝ) T) t

/-- A matrix-valued function is `C^∞` on `s` (every entry is `C^∞` on `s`). -/
def MatContDiffOn {n : Type} (X : ℝ → Matrix n n ℂ) (s : Set ℝ) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun z => X z i j) s

/-- The `k`-th derivative within `s` of a matrix-valued function, entrywise. -/
noncomputable def matIterDerivWithin {n : Type} (k : ℕ) (X : ℝ → Matrix n n ℂ) (s : Set ℝ)
    (z : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => iteratedDerivWithin k (fun w => X w i j) s z

/-- **Denjoy–Carleman weights** (21): `M_n = n! · [log(n + e)]^{q n}`, natural logarithm. -/
noncomputable def Mw (q : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * Real.log ((n : ℝ) + Real.exp 1) ^ (q * n)

/-- Half the eigenvalue gap of a Hermitian `2 × 2` matrix:
`r = √(|(K₀₀ − K₁₁)/2|² + |K₀₁|²)`; the eigenvalues are `t ± r` with `t = (K₀₀ + K₁₁)/2`. -/
noncomputable def halfGap2 (K : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (Complex.normSq ((K 0 0 - K 1 1) / 2) + Complex.normSq (K 0 1))

/-- **Ground-state projector of a Hermitian `2 × 2` matrix**,
`P = ½ (I − (K − t I)/r)` with `t = (K₀₀ + K₁₁)/2`, `r = halfGap2 K`. For Hermitian `K` with
`r > 0` one has `(K − t I)² = r² I`, so `P² = P`, `P* = P` and `K P = (t − r) P`: `P` is the
projector onto the eigenspace of the lower eigenvalue. -/
noncomputable def groundProj2 (K : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - ((halfGap2 K)⁻¹ : ℂ) • (K - ((K 0 0 + K 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))

/-- **Inverse on `[0, 1]`.** `invOnUnit Θ y = sup {s ∈ [0, 1] | Θ s ≤ y}`. For `Θ` continuous and
strictly increasing on `[0, 1]` and `Θ 0 ≤ y ≤ Θ 1` this is the unique `s ∈ [0, 1]` with
`Θ s = y`. -/
noncomputable def invOnUnit (Θ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sSup {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ Θ s ≤ y}

end AdiabaticQPE


