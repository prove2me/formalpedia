-- Prove2me | Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
-- name    : BispelsEtAl2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:38:36.136294+00:00
-- url     : https://prove2.me/theorems/eed67098-aee3-5c7f-ad47-55dcf9c20fbc
-- title:
--   Repintegers, repstrings, Sierpiński and Riesel numbers, covering method
-- statement:
--   Definitions of Bispels et al. (2026).
--
--   1. $N$ is **composite** if $N>1$ and $N$ is not prime.
--   2. A **Sierpiński number** is an odd $k$ with $k\cdot2^n+1$ composite for all $n\ge1$; a **Riesel number** is an odd $k$ with $k\cdot2^n-1$ composite for all $n\ge1$.
--   3. $\ell=\lfloor\log_b k\rfloor+1$; the **$b$-repinteger** is $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ and the **$b$-repstring** is $k_b^{(z;t)}=k\,(b^{(z+\ell)t}-1)/(b^{z+\ell}-1)$.
--   4. A list of congruences $r_j \bmod m_j$ is a **covering system** if every integer satisfies one of them.
--   5. The **covering system method** for Sierpiński (Riesel) numbers: a covering system, distinct primes $p_j\mid 2^{m_j}-1$ with $m_j>0$, and $p_j\mid k\cdot2^{r_j}+1$ ($p_j\mid k\cdot2^{r_j}-1$) for every $j$.
--
--   **Formalization Note** Division and subtraction are on natural numbers; for $b\ge2$ the divisions are exact.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 pp. 1-3: abstract, Section 1 and Section 2.

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup

namespace BispelsEtAl2026

/-- `N` is composite: `N > 1` and `N` is not prime. -/
def IsComposite (N : ℕ) : Prop := 1 < N ∧ ¬ N.Prime

/-- A Sierpiński number: an odd `k` such that `k·2^n + 1` is composite for every positive `n`. -/
def IsSierpinski (k : ℕ) : Prop := Odd k ∧ ∀ n : ℕ, 0 < n → IsComposite (k * 2 ^ n + 1)

/-- A Riesel number: an odd `k` such that `k·2^n − 1` is composite for every positive `n`. -/
def IsRiesel (k : ℕ) : Prop := Odd k ∧ ∀ n : ℕ, 0 < n → IsComposite (k * 2 ^ n - 1)

/-- The number of base-`b` digits of `k`: `ℓ = ⌊log_b k⌋ + 1`. -/
def digitLength (b k : ℕ) : ℕ := Nat.log b k + 1

/-- The `b`-repinteger `k_b^{(t)} = k (b^{ℓ t} − 1)/(b^ℓ − 1)` with `ℓ = ⌊log_b k⌋ + 1`:
`k` written `t` times in base `b`. When `k < b` it is the `b`-repdigit with digit `k`. -/
def repinteger (b k t : ℕ) : ℕ :=
  k * ((b ^ (digitLength b k * t) - 1) / (b ^ digitLength b k - 1))

/-- The `b`-repstring `k_b^{(z;t)} = k (b^{(z+ℓ) t} − 1)/(b^{z+ℓ} − 1)`: `k` written `t` times in
base `b`, with `z` zeros inserted between consecutive copies. -/
def repstring (b k z t : ℕ) : ℕ :=
  k * ((b ^ ((z + digitLength b k) * t) - 1) / (b ^ (z + digitLength b k) - 1))

/-- A finite list of congruences `n ≡ r (mod m)`, given as pairs `(r, m)`, is a covering system
if every integer satisfies at least one of them (Section 2). -/
def IsCoveringSystem (C : List (ℕ × ℕ)) : Prop :=
  ∀ n : ℤ, ∃ c ∈ C, n ≡ (c.1 : ℤ) [ZMOD (c.2 : ℤ)]

/-- The covering system method of Section 2 for Sierpiński numbers: triples `(r_j, m_j, p_j)` such
that the congruences `r_j (mod m_j)` form a covering system, each `p_j` is a prime divisor of
`2^{m_j} − 1`, the primes `p_j` are distinct, and `k ≡ −2^{−r_j} (mod p_j)`, written
`p_j ∣ k·2^{r_j} + 1`. -/
def SierpinskiCoveringMethod (k : ℕ) (C : List (ℕ × ℕ × ℕ)) : Prop :=
  IsCoveringSystem (C.map fun c => (c.1, c.2.1)) ∧
  (∀ c ∈ C, 0 < c.2.1 ∧ c.2.2.Prime ∧ c.2.2 ∣ 2 ^ c.2.1 - 1 ∧ c.2.2 ∣ k * 2 ^ c.1 + 1) ∧
  (C.map fun c => c.2.2).Nodup

/-- The covering system method of Section 2 for Riesel numbers: as above, with
`k ≡ 2^{−r_j} (mod p_j)`, written `p_j ∣ k·2^{r_j} − 1`. -/
def RieselCoveringMethod (k : ℕ) (C : List (ℕ × ℕ × ℕ)) : Prop :=
  IsCoveringSystem (C.map fun c => (c.1, c.2.1)) ∧
  (∀ c ∈ C, 0 < c.2.1 ∧ c.2.2.Prime ∧ c.2.2 ∣ 2 ^ c.2.1 - 1 ∧ c.2.2 ∣ k * 2 ^ c.1 - 1) ∧
  (C.map fun c => c.2.2).Nodup

end BispelsEtAl2026


