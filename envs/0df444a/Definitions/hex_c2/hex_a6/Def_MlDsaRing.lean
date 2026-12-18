-- Prove2me | Definitions.hex_c2.hex_a6.Def_MlDsaRing
-- name    : MlDsaRing
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T01:41:39.488487+00:00
-- url     : https://prove2.me/theorems/c2a63644-cae4-5a05-9099-26c676047f40
-- title:
--   ML-DSA ring R_q = Z_q[X]/(X^n+1): product of coefficient vectors and the infinity norm
-- statement:
--   **The ring $R_q=\mathbb Z_q[X]/(X^{256}+1)$ and its norm, as used by ML-DSA.** FIPS 204 works with polynomials of degree below $n=256$ whose coefficients lie in $\mathbb Z_q$, multiplied modulo $X^n+1$. This definition stores a polynomial as its coefficient vector $a=(a_0,\dots,a_{n-1})$ over a commutative ring $R$ (so $R=\mathbb Z$ or $R=\mathbb Z/q$).
--
--   * **`negMul`** (product modulo $X^n+1$): $(a\cdot b)_k=\sum_{i\le k}a_i\,b_{k-i}-\sum_{i>k}a_i\,b_{k+n-i}$.
--   * **`ofCoeffs`**: the element $\sum_i a_i X^i$ of the quotient ring $R[X]/(X^n+1)$ (`AdjoinRoot`).
--   * **`weight`**: the number of nonzero coefficients.
--   * **`normQ`** (FIPS 204 Section 2.3): for an integer $x$ standing for an element of $\mathbb Z_q$, $\|x\|_\infty=|x\bmod^{\pm}q|$, the absolute value of the centered representative (the function `modPM` of the rounding definition).
--   * **`polyNorm`**: the largest `normQ` over the coefficients.
--
--   Not modeled: the number-theoretic transform (the standard computes the same product by it), the sampling of challenge polynomials, and any signing or verification algorithm. The size $n$ and the modulus are parameters ($n=256$, $q=8380417$ in FIPS 204).
--
--   That `negMul` is the product of the two polynomials in `R[X]/(X^n + 1)` is the identity $\sum_k(a\cdot b)_kx^k=(\sum_ia_ix^i)(\sum_jb_jx^j)$ for $x^n=-1$; it is the instance at the root of the quotient ring of the already published `IntMul.HvdH.eval_negacyclic`, and is also proved locally (`proofs/Sol_ofCoeffs_negMul.lean`).
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 2.3 (norm), Section 2.5 (ring R_q), Table 1 (beta = tau * eta), Algorithm 7 lines 21 to 23

import Mathlib
import Definitions.hex_82.hex_ea.Def_MlDsaRound

/-!
# ML-DSA ring `R_q = Z_q[X]/(X^n + 1)`: coefficient-vector multiplication and norms

FIPS 204 Section 2.5 / Section 6: elements of `R_q` are polynomials of degree below `n = 256` with
coefficients in `Z_q`, multiplied modulo `X^n + 1`. A polynomial is stored here as its coefficient
vector `Fin n → R`. `negMul` is the product of two such vectors reduced by `X^n = -1`.
The infinity norm of FIPS 204 Section 2.3 uses centered representatives of `Z_q`
(`MlDsaRound.modPM`). Not modeled: the NTT, the ring `Z_q` itself as a quotient, any algorithm.
-/

namespace MlDsaRing

/-- Product in `R[X]/(X^n + 1)` of two polynomials given by coefficient vectors:
the coefficient of `X^k` is `∑_{i ≤ k} a_i b_{k-i} - ∑_{i > k} a_i b_{k+n-i}`. -/
def negMul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a b : Fin n → R) : Fin n → R :=
  fun k => ∑ i : Fin n, (if i ≤ k then (1 : R) else -1) * a i * b (k - i)

/-- The polynomial `∑ a_i X^i` in `R[X]/(X^n + 1)` (`AdjoinRoot (X^n + 1)`). -/
noncomputable def ofCoeffs (R : Type*) [CommRing R] (n : ℕ) (a : Fin n → R) :
    AdjoinRoot ((Polynomial.X : Polynomial R) ^ n + 1) :=
  ∑ i : Fin n, AdjoinRoot.of _ (a i) * AdjoinRoot.root _ ^ (i : ℕ)

/-- Number of nonzero coefficients. -/
def weight {R : Type*} [Zero R] [DecidableEq R] {n : ℕ} (a : Fin n → R) : ℕ :=
  (Finset.univ.filter (fun i => a i ≠ 0)).card

/-- FIPS 204 Section 2.3: for an integer `x` standing for an element of `Z_q`, `‖x‖∞ = |x mod± q|`. -/
def normQ (q : ℕ) (x : ℤ) : ℕ := (MlDsaRound.modPM x q).natAbs

/-- Infinity norm of a polynomial given by integer coefficients: the maximum of `normQ` over the
coefficients. -/
def polyNorm {n : ℕ} (q : ℕ) (a : Fin n → ℤ) : ℕ := Finset.univ.sup (fun i => normQ q (a i))

end MlDsaRing


