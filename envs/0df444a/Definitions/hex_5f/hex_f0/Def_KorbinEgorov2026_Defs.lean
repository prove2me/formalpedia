-- Prove2me | Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
-- name    : KorbinEgorov2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:01.413439+00:00
-- url     : https://prove2.me/theorems/5ff0dbad-fe97-5db6-ab26-ad73bf2f96c6
-- title:
--   Uniform Hurwitz stability: polynomial families, Hurwitz determinants, shifted coefficients
-- statement:
--   A coefficient vector q : Fin n -> R encodes p_q(z) = z^n + a_1 z^(n-1) + ... + a_n with a_(k+1) = q k (evalP). IsHurwitzStable q: every complex root of p_q has negative real part. IsUniformlyHurwitz Q (Definition 1): some delta > 0 has Re r < -delta for every root r of every p_q, q in Q. coeffA: a_k with a_0 = 1 and a_k = 0 outside 0..n. hurwitzMinor q k: the k-th leading principal minor Delta_k of the Hurwitz matrix with (i, j) entry a_(2i - j). shiftCoeff q delta: the coefficients b_k of p_q(z - delta), equation (b_k). dMinor q k: Delta'_k, minus the derivative at delta = 0 of the k-th Hurwitz minor of the shifted polynomial. gc0, gc1: c_0 = g(0) and c_1 = -g'(0) for g(x) = prod (rho_i - x). lam k = pi^2 k^2, and the four application families of Section 6.
-- source:
--   A. Korbin, A. Egorov, Uniform Hurwitz Stability of Polynomial Families with Unbounded Coefficients, arXiv:2612.11199 (2026), Sections 3 and 5, equations (b_k), (Delta), Section 6

import Mathlib

/-!
# Uniform Hurwitz stability of polynomial families

Definitions for A. Korbin and A. Egorov, "Uniform Hurwitz Stability of Polynomial Families
with Unbounded Coefficients", arXiv:2612.11199 (2026).

A coefficient vector `q : Fin n → ℝ` encodes the monic polynomial
`p_q(z) = z^n + a_1 z^(n-1) + ... + a_n` with `a_(k+1) = q k`.
-/

set_option autoImplicit false

namespace KorbinEgorov2026

open Polynomial

/-- `p_q(z) = z^n + a_1 z^(n-1) + ... + a_n`, where `a_(k+1) = q k`. -/
noncomputable def evalP {n : ℕ} (q : Fin n → ℝ) (z : ℂ) : ℂ :=
  z ^ n + ∑ k : Fin n, (q k : ℂ) * z ^ (n - 1 - (k : ℕ))

/-- `p_q` is Hurwitz stable: every complex root has negative real part. -/
def IsHurwitzStable {n : ℕ} (q : Fin n → ℝ) : Prop :=
  ∀ z : ℂ, evalP q z = 0 → z.re < 0

/-- Definition 1: the family `{p_q : q ∈ Q}` is uniformly Hurwitz stable: there is `δ > 0`
with `Re r < -δ` for every root `r` of every member. -/
def IsUniformlyHurwitz {n : ℕ} (Q : Set (Fin n → ℝ)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Q, ∀ z : ℂ, evalP q z = 0 → z.re < -δ

/-- The coefficient `a_k` of `p_q`, with `a_0 = 1` and `a_k = 0` for `k < 0` or `k > n`. -/
def coeffA {n : ℕ} (q : Fin n → ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else if h : 1 ≤ k ∧ k ≤ n then q ⟨k.toNat - 1, by omega⟩ else 0

/-- The `k`-th Hurwitz determinant `Δ_k`: the leading principal `k × k` minor of the Hurwitz
matrix, whose `(i, j)` entry (1-based) is `a_(2i - j)`. -/
noncomputable def hurwitzMinor {n : ℕ} (q : Fin n → ℝ) (k : ℕ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin k => coeffA q (2 * (i : ℤ) - (j : ℤ) + 1))

/-- The coefficients `b_1, ..., b_n` of `f_q(z) = p_q(z - δ)`, equation (b_k):
`b_K = ∑_{j=0}^{K} (-1)^j C(n-K+j, j) a_(K-j) δ^j`, stored as `b_(k+1) = shiftCoeff q δ k`. -/
def shiftCoeff {n : ℕ} (q : Fin n → ℝ) (δ : ℝ) : Fin n → ℝ := fun k =>
  ∑ j ∈ Finset.range ((k : ℕ) + 2),
    (-1 : ℝ) ^ j * ((n - ((k : ℕ) + 1) + j).choose j : ℝ) *
      coeffA q ((k : ℤ) + 1 - (j : ℤ)) * δ ^ j

/-- `Δ'_k`: minus the derivative at `δ = 0` of the `k`-th Hurwitz determinant of the
shifted polynomial `f_q`, so that `Δ̃_k(δ) = Δ_k - Δ'_k δ + ...` as in equation (Delta). -/
noncomputable def dMinor {n : ℕ} (q : Fin n → ℝ) (k : ℕ) : ℝ :=
  -deriv (fun δ : ℝ => hurwitzMinor (shiftCoeff q δ) k) 0

/-- For the polynomial `g(x) = ∏ (ρ_i - x)` (leading factor `c_l` normalized away): `c_0 = g(0)`. -/
noncomputable def gc0 {l : ℕ} (ρ : Fin l → ℂ) : ℂ :=
  (∏ i, (C (ρ i) - X)).eval 0

/-- For `g(x) = ∏ (ρ_i - x) = c_0 - c_1 x + ...`: `c_1 = -g'(0)`. -/
noncomputable def gc1 {l : ℕ} (ρ : Fin l → ℂ) : ℂ :=
  -((derivative (∏ i, (C (ρ i) - X))).eval 0)

/-- Eigenvalues `λ_k = π² k²` of `-Δ` on `(0, 1)` with Dirichlet conditions. -/
noncomputable def lam (k : ℕ) : ℝ := Real.pi ^ 2 * (k : ℝ) ^ 2

/-- Section 6.1: heat equation with kernel `β e^{α t}`,
`P_k(s) = s² + (λ_k - α) s - (β + λ_k α)`, `k ≥ 1`. -/
noncomputable def heatFamily (α β : ℝ) : Set (Fin 2 → ℝ) :=
  {q | ∃ k : ℕ, 1 ≤ k ∧ q = ![lam k - α, -(β + lam k * α)]}

/-- Section 6.2: wave equation with kernel `β e^{α t}`,
`P_k(s) = s³ - α s² + λ_k s + λ_k (β - α)`, `k ≥ 1`. -/
noncomputable def waveFamily (α β : ℝ) : Set (Fin 3 → ℝ) :=
  {q | ∃ k : ℕ, 1 ≤ k ∧ q = ![-α, lam k, lam k * (β - α)]}

/-- Section 6.3: wave equation with kernel `e^{-2t} - 4 e^{-3t}`,
`P_k(s) = s⁴ + 5 s³ + (6 + λ_k) s² + 2 λ_k s + λ_k`, `k ≥ 1`. -/
noncomputable def signChangingFamily : Set (Fin 4 → ℝ) :=
  {q | ∃ k : ℕ, 1 ≤ k ∧ q = ![5, 6 + lam k, 2 * lam k, lam k]}

/-- Section 6.4: wave equation with kernel `-e^{-2t} - 3 e^{-4t}`,
`P_k(s) = s⁴ + 6 s³ + (8 + λ_k) s² + 2 λ_k s - 2 λ_k`. -/
noncomputable def sumExpPoly (k : ℕ) : Fin 4 → ℝ :=
  ![6, 8 + lam k, 2 * lam k, -2 * lam k]

end KorbinEgorov2026


