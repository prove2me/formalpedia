-- Prove2me | Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
-- name    : JezernikReineke2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:55:15.332176+00:00
-- url     : https://prove2.me/theorems/9cc806ad-166d-5899-885c-a9d91124e9b7
-- title:
--   Dimension expanders, quiver subrepresentations, Euler form, q-binomials, C_q, witnesses
-- statement:
--   F is a finite field with q elements and the ambient space is F^n. A k-tuple T of n x n matrices acts on subspaces. expandSpan T U = U + T_1 U + ... + T_k U. IsExpander T eps: dim(U + sum T_i U) >= (1 + eps) dim U for every subspace U with 2 dim U <= n. IsSubrep T U W: U <= W and T_i U <= W for all i. failProb F k n eps is the probability that a uniformly random k-tuple is not an eps-expander, and mean F k n f is the expectation of f. numSubreps T d e counts subrepresentations (U, W) with dim U = d, dim W = e. Eform k n d e = d(n - d) + e(n - e) - (k + 1) d (n - e). Ppoly k x = x^2 - (k + 1) x + (k - 1), with roots epsOpt k = (k + 1 - sqrt(k^2 - 2k + 5))/2 and epsHat k = k + 1 - epsOpt k. qBinom q n d is the Gaussian binomial coefficient, Cq q = prod over i >= 1 of (1 - q^(-i))^(-1) (supremum of partial products), lam q = Cq q^2 / q. For k = 2: LW T W = {w in W : T_1 w, T_2 w in W}; numWitnesses T d r counts subspaces W of dimension d + r with dim LW >= d; numPairs T d r u w counts pairs of subrepresentations of dimension vector (d, d + r) with W != W', dim(U cap U') = u, dim(W cap W') = 2r + w.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Sections 2 and 3

import Mathlib

/-!
# Definitions for Jezernik and Reineke, "Optimality of finite field dimension expanders"
(arXiv:2610.32394, 2026)

* `F` is a finite field with `q = Fintype.card F` elements; the ambient space is `F^n = Fin n → F`.
* A `k`-tuple `T : Fin k → Matrix (Fin n) (Fin n) F` acts on subspaces through `Matrix.toLin'`.
* `expandSpan T U = U + T_1 U + ... + T_k U`.
* `IsExpander T ε`: `dim (U + T_1 U + ... + T_k U) ≥ (1 + ε) dim U` for every subspace `U` with
  `dim U ≤ n / 2` (written `2 dim U ≤ n`).
* `IsSubrep T U W`: `(U, W)` is a subrepresentation of `1_n, T_1, ..., T_k`, i.e. `U ≤ W` and
  `T_i U ≤ W` for all `i`.
* A random tuple is uniform on `Fin k → Matrix (Fin n) (Fin n) F` (independent uniform entries);
  `failProb F k n ε` is the probability that it is not an `ε`-expander and `mean F k n f` is the
  expectation of `f`.
* `numSubreps T d e` counts subrepresentations of dimension vector `(d, e)`.
* `Eform k n d e = d (n - d) + e (n - e) - (k + 1) d (n - e)` is the Euler form
  `⟨(d, e), (n - d, n - e)⟩`.
* `epsOpt k = (k + 1 - √(k² - 2k + 5)) / 2` and `epsHat k = k + 1 - epsOpt k` are the roots of
  `Ppoly k x = x² - (k + 1) x + (k - 1)`.
* `qBinom q n d = Π_{i < d} (q^(n-i) - 1) / (q^(i+1) - 1)` is the Gaussian binomial coefficient.
* `Cq q = Π_{i ≥ 1} (1 - q^(-i))⁻¹`, written as the supremum of the (increasing) partial products.
* Section 3.3 (`k = 2`): `LW T W = {w ∈ W | T_1 w, T_2 w ∈ W}`; `W` of dimension `d + r` is a witness
  if `dim LW T W ≥ d`; `numWitnesses T d r` counts witnesses (the random variable `X`);
  `numPairs T d r u w` counts pairs of subrepresentations `(U, W)`, `(U', W')` of dimension vector
  `(d, d + r)` with `W ≠ W'`, `dim (U ∩ U') = u` and `dim (W ∩ W') = 2r + w`.
-/

open Module

namespace JezernikReineke2026

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- `U + T_1 U + ... + T_k U`. -/
noncomputable def expandSpan {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F)
    (U : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  U ⊔ ⨆ i, U.map (Matrix.toLin' (T i))

/-- `T` is an `ε`-expander: `dim (U + Σ T_i U) ≥ (1 + ε) dim U` whenever `dim U ≤ n / 2`. -/
def IsExpander {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (ε : ℝ) : Prop :=
  ∀ U : Submodule F (Fin n → F), 2 * finrank F U ≤ n →
    (1 + ε) * (finrank F U : ℝ) ≤ (finrank F (expandSpan F T U) : ℝ)

/-- `(U, W)` is a subrepresentation of the quiver representation `1_n, T_1, ..., T_k`. -/
def IsSubrep {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F)
    (U W : Submodule F (Fin n → F)) : Prop :=
  U ≤ W ∧ ∀ i, U.map (Matrix.toLin' (T i)) ≤ W

/-- Probability that a uniformly random `k`-tuple of `n × n` matrices is not an `ε`-expander. -/
noncomputable def failProb (k n : ℕ) (ε : ℝ) : ℝ :=
  (Nat.card {T : Fin k → Matrix (Fin n) (Fin n) F // ¬ IsExpander F T ε} : ℝ) /
    (Nat.card (Fin k → Matrix (Fin n) (Fin n) F) : ℝ)

/-- Expectation of `f` for a uniformly random `k`-tuple of `n × n` matrices. -/
noncomputable def mean (k n : ℕ) (f : (Fin k → Matrix (Fin n) (Fin n) F) → ℝ) : ℝ :=
  (∑ T : Fin k → Matrix (Fin n) (Fin n) F, f T) /
    (Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) : ℝ)

/-- Number of subrepresentations of dimension vector `(d, e)`. -/
noncomputable def numSubreps {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d e : ℕ) : ℕ :=
  Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
    finrank F p.1 = d ∧ finrank F p.2 = e ∧ IsSubrep F T p.1 p.2}

/-- The Euler form `E(d, e) = d (n - d) + e (n - e) - (k + 1) d (n - e)`. -/
def Eform (k : ℕ) (n d e : ℝ) : ℝ := d * (n - d) + e * (n - e) - (k + 1) * d * (n - e)

/-- `P(x) = x² - (k + 1) x + (k - 1)`. -/
def Ppoly (k : ℕ) (x : ℝ) : ℝ := x ^ 2 - (k + 1) * x + ((k : ℝ) - 1)

/-- The optimal expansion coefficient `ε_opt = (k + 1 - √(k² - 2k + 5)) / 2`. -/
noncomputable def epsOpt (k : ℕ) : ℝ := ((k : ℝ) + 1 - Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5)) / 2

/-- The other root `ε̂_opt = k + 1 - ε_opt`. -/
noncomputable def epsHat (k : ℕ) : ℝ := (k : ℝ) + 1 - epsOpt k

/-- The Gaussian binomial coefficient `[n choose d]_q`. -/
noncomputable def qBinom (q : ℝ) (n d : ℕ) : ℝ :=
  ∏ i ∈ Finset.range d, (q ^ (n - i) - 1) / (q ^ (i + 1) - 1)

/-- `C_q = Π_{i ≥ 1} (1 - q^(-i))⁻¹`, the supremum of its increasing partial products. -/
noncomputable def Cq (q : ℝ) : ℝ :=
  ⨆ N : ℕ, ∏ i ∈ Finset.range N, (1 - q ^ (-((i : ℤ) + 1)))⁻¹

/-- `λ_q = C_q² q⁻¹`. -/
noncomputable def lam (q : ℝ) : ℝ := Cq q ^ 2 / q

/-- `L_W = {w ∈ W | T_i w ∈ W for all i}`, the largest `U` with `(U, W)` a subrepresentation. -/
noncomputable def LW {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F)
    (W : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  W ⊓ ⨅ i, W.comap (Matrix.toLin' (T i))

/-- The number `X` of witnesses: subspaces `W` of dimension `d + r` with `dim L_W ≥ d`. -/
noncomputable def numWitnesses {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d r : ℕ) : ℕ :=
  Nat.card {W : Submodule F (Fin n → F) // finrank F W = d + r ∧ d ≤ finrank F (LW F T W)}

/-- Pairs of subrepresentations `(U, W) ≠ (U', W')` of dimension vector `(d, d + r)` with `W ≠ W'`,
`dim (U ∩ U') = u` and `dim (W ∩ W') = 2r + w`. -/
noncomputable def numPairs {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (d r u w : ℕ) : ℕ :=
  Nat.card {p : (Submodule F (Fin n → F) × Submodule F (Fin n → F)) ×
      (Submodule F (Fin n → F) × Submodule F (Fin n → F)) //
    finrank F p.1.1 = d ∧ finrank F p.1.2 = d + r ∧ IsSubrep F T p.1.1 p.1.2 ∧
    finrank F p.2.1 = d ∧ finrank F p.2.2 = d + r ∧ IsSubrep F T p.2.1 p.2.2 ∧
    p.1.2 ≠ p.2.2 ∧ finrank F ↥(p.1.1 ⊓ p.2.1) = u ∧ finrank F ↥(p.1.2 ⊓ p.2.2) = 2 * r + w}

end JezernikReineke2026


