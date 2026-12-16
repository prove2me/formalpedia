-- Prove2me | Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
-- name    : AfifurrahmanWicaksono2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:13:44.90384+00:00
-- url     : https://prove2.me/theorems/ce13962e-b068-5d6f-85d7-d688f3fdd25b
-- title:
--   Integer matrices of bounded height, diagonalizability over C, the counts N_n, R_n, R^SL_n, C_2, P_2, M(K,H), tau_H and the constants
-- statement:
--   InBox H A: every entry of the integer matrix A has absolute value at most H (A in M_n(Z; H)). IsDiagonalizableC A: A is similar over C to a diagonal matrix. HasRepeatedEigenvalue A: (X - lambda)^2 divides the characteristic polynomial for some complex lambda. R n H, N n H, RSL n H count matrices in M_n(Z; H) with a repeated eigenvalue, that are nondiagonalizable, and that are nondiagonalizable with determinant 1. C2 H a counts 2 x 2 matrices in the box with characteristic polynomial (x - a)^2; P2 H a those with eigenvalue a. M K H = #{(p, q, r): 1 <= p <= K, 1 <= q, r <= H, p^2 = qr}; Mtup H is the paper's M(H) = #{(a, q, r, p): |a| <= H, 1 <= q, r <= H, p^2 = qr, 1 <= p <= H - |a|}; tauH H n = #{(a, b) in [1, H]^2 : ab = n}; sumKX and sumKXphi are the sums over k x^2 <= X of x and of k x^2 phi(x). Constants: gamma, zeta(2), zeta'(2), omega, kappa, eta, omega_0 = 8 omega + 8 - 8 eta, omega_1 = 4 omega + 4, and C of Lemma 2.6.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Sections 1 to 2

import Mathlib

/-!
# Definitions for Afifurrahman and Wicaksono, "Statistics of nondiagonalizable integer matrices"

Source: M. Afifurrahman and W. B. Wicaksono, arXiv:2612.19925 (2026).

Everything here is a plain definition; no theorems are asserted.

Conventions.
* The height bound `H` is a natural number. The paper allows real `H > 0`, but
  `M_n(ℤ; H)` only depends on `⌊H⌋`, so nothing is lost for the counting functions.
* "Diagonalizable" and "eigenvalue" are taken over `ℂ`, as in the paper: an integer matrix
  is diagonalizable when it is similar over `ℂ` to a diagonal matrix.
* `ζ(2)` is Mathlib's `riemannZeta 2` (real part) and `ζ'(2)` is the real part of the
  complex derivative of `riemannZeta` at `2`; `γ` is `Real.eulerMascheroniConstant`.
-/

set_option autoImplicit false

open Polynomial

namespace AfifurrahmanWicaksono2026

/-- `A ∈ M_n(ℤ; H)`: every entry of `A` has absolute value at most `H`. -/
def InBox {n : ℕ} (H : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, |A i j| ≤ (H : ℤ)

/-- An integer matrix viewed as a complex matrix. -/
def toC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  A.map (Int.castRingHom ℂ)

/-- `A` is diagonalizable (over `ℂ`): `P A P⁻¹` is diagonal for some invertible complex `P`. -/
def IsDiagonalizableC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧
    ∃ d : Fin n → ℂ, P * toC A * P⁻¹ = Matrix.diagonal d

/-- `A` has a repeated eigenvalue: some `λ ∈ ℂ` is a root of multiplicity at least two of
the characteristic polynomial. -/
def HasRepeatedEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ lam : ℂ, (X - C lam) ^ 2 ∣ (toC A).charpoly

/-- `R_n(H)`: the number of matrices in `M_n(ℤ; H)` with a repeated eigenvalue. -/
noncomputable def R (n H : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℤ // InBox H A ∧ HasRepeatedEigenvalue A}

/-- `N_n(H)`: the number of nondiagonalizable matrices in `M_n(ℤ; H)`. -/
noncomputable def N (n H : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℤ // InBox H A ∧ ¬ IsDiagonalizableC A}

/-- `R^{SL}_n(H)`: the number of nondiagonalizable matrices of determinant `1` in
`M_n(ℤ; H)` (the paper: "the number of such matrices", i.e. nondiagonalizable ones in
`SL_n(ℤ)`). -/
noncomputable def RSL (n H : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℤ // InBox H A ∧ A.det = 1 ∧ ¬ IsDiagonalizableC A}

/-- `C_2(H; (x - α)^2)`: the number of matrices in `M_2(ℤ; H)` with characteristic
polynomial `(x - α)^2`. -/
noncomputable def C2 (H : ℕ) (α : ℤ) : ℕ :=
  Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ // InBox H A ∧ A.charpoly = (X - C α) ^ 2}

/-- `P_2(H; α)`: the number of matrices in `M_2(ℤ; H)` having `α` as an eigenvalue. -/
noncomputable def P2 (H : ℕ) (α : ℤ) : ℕ :=
  Nat.card {A : Matrix (Fin 2) (Fin 2) ℤ // InBox H A ∧ A.charpoly.IsRoot α}

/-- `M(K, H)`: the number of integer triples `(p, q, r)` with `0 < p ≤ K`, `0 < q, r ≤ H`
and `p^2 = q r`. -/
def M (K H : ℕ) : ℕ :=
  ((Finset.Icc 1 K ×ˢ Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
    (fun x => x.1 ^ 2 = x.2.1 * x.2.2)).card

/-- The paper's `M(H)` (eqn:pqra): integer tuples `(p, q, r, α)` with `|α| ≤ H`,
`1 ≤ q, r ≤ H`, `p^2 = q r` and `1 ≤ p ≤ H - |α|`. -/
noncomputable def Mtup (H : ℕ) : ℕ :=
  ((Finset.Icc (-(H : ℤ)) (H : ℤ) ×ˢ Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ Finset.Icc (1 : ℤ) (H : ℤ) ×ˢ
      Finset.Icc (1 : ℤ) (H : ℤ)).filter
    (fun x => x.2.2.2 ^ 2 = x.2.1 * x.2.2.1 ∧ x.2.2.2 ≤ (H : ℤ) - (x.1.natAbs : ℤ))).card

/-- The restricted divisor function `τ_H(n) = #{(a, b) : n = a b, 1 ≤ a, b ≤ H}`. -/
def tauH (H n : ℕ) : ℕ :=
  ((Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun x => x.1 * x.2 = n)).card

/-- The sum over `k x^2 ≤ X` (`k, x ≥ 1`) of `x`, the left side of Proposition prp:kx. -/
def sumKX (X : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 X, x * (X / x ^ 2)

/-- The sum over `k x^2 ≤ X` (`k, x ≥ 1`) of `k x^2 φ(x)`, the left side of Proposition prp:kxv. -/
def sumKXphi (X : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / x ^ 2), k * x ^ 2 * Nat.totient x

/-- Euler's constant `γ`. -/
noncomputable def γ : ℝ := Real.eulerMascheroniConstant

/-- `ζ(2)`. -/
noncomputable def zeta2 : ℝ := (riemannZeta 2).re

/-- `ζ'(2)`. -/
noncomputable def zetaDeriv2 : ℝ := (deriv riemannZeta (2 : ℂ)).re

/-- `ω = ζ(2)⁻¹ (3γ - 1 - 2 ζ'(2)/ζ(2)) - 1` (paper, eqn:omega). -/
noncomputable def ω : ℝ := (1 / zeta2) * (3 * γ - 1 - 2 * zetaDeriv2 / zeta2) - 1

/-- `κ = (6/π²)(γ - ζ'(2)/ζ(2))` (paper, Lemma lem:est). -/
noncomputable def κ : ℝ := 6 / Real.pi ^ 2 * (γ - zetaDeriv2 / zeta2)

/-- `η = κ/2 + 3γ/(2π²) - 3/(4π²)` (paper, Proposition prp:kxv). -/
noncomputable def η : ℝ := κ / 2 + 3 / (2 * Real.pi ^ 2) * γ - 3 / (4 * Real.pi ^ 2)

/-- `ω₀ = 8ω + 8 - 8η` (paper, eqn:omega0). -/
noncomputable def ω₀ : ℝ := 8 * ω + 8 - 8 * η

/-- `ω₁ = 4ω + 4` (paper, eqn:omega1). -/
noncomputable def ω₁ : ℝ := 4 * ω + 4

/-- `C = (48/π²)(4γ - 12 ζ'(2)/π² - 1)` (paper, Lemma lem:ACZ). -/
noncomputable def Cacz : ℝ := 48 / Real.pi ^ 2 * (4 * γ - 12 * zetaDeriv2 / Real.pi ^ 2 - 1)

end AfifurrahmanWicaksono2026


