-- Prove2me | Definitions.hex_b8.hex_62.Def_CitySieve
-- name    : CitySieve
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-05T02:31:04.617295+00:00
-- url     : https://prove2.me/theorems/b8622af5-3e23-5d0d-9e1a-792820a19f36
-- title:
--   Smoothness, de Bruijn's ψ, L-notation, and the base-m number field sieve
-- statement:
--   Shared definitions (namespace `CitySieve`).
--
--   - $\mathrm{SmoothOver}(P,q)$: $q\ne0$ and every prime factor of $|q|$ lies in the finite set $P$. $\mathrm{IsSmooth}(B,z)$: $z\ne0$ and every prime factor of $|z|$ is at most $B$.
--   - $\psi(X,B)=\#\{1\le k\le X : \text{every prime factor of } k \text{ is}\le B\}$.
--   - $\mathrm{smoothProb}(X,B,\delta)=u^{-u(1+\delta)}$ with $u=\log X/\log B$ (real logarithm and real power).
--   - $L_x[a,c]=\exp\big(c(\log x)^a(\log\log x)^{1-a}\big)$.
--   - $c_i$ is the $i$-th base-$m$ digit of $n$ ($0$ past the last digit), and $F(a,b)=\sum_{i\le d}c_i a^i b^{d-i}$.
--   - The region is $[-U,U]\times[1,U]\subset\mathbb Z^2$, and $\mathrm{relations}(n,m,d,U,B)$ is the set of pairs in the region with $a-bm$ and $F(a,b)$ both $B$-smooth. $\mathrm{Xbound}(m,d,U)=2(d+1)m^2U^{d+1}$.
--   - Parameters: $\beta_0=(8/9)^{1/3}$, $d(n)=\lceil(3\log n/\log\log n)^{1/3}\rceil$, $m(n)=\lfloor n^{1/d(n)}\rfloor$, $B_\beta(n)=\lceil L_n[1/3,\beta]\rceil$.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17

import Mathlib

/-!
# Factoring by congruences of squares: linear algebra, randomization, sieving, and the
# heuristic running time of the general number field sieve

Shared definitions for the `CitySieve` mission. It complements the proved Prove2Me mission
*General Number Field Sieve: Congruence of Squares* (namespace `GNFS`), which covers the
algebraic correctness of the NFS postprocessing step.

* `SmoothOver P q`: the nonzero integer `q` has all its prime factors in the factor base `P`.
* `IsSmooth B z`: the nonzero integer `z` is `B`-smooth.
* `psi X B`: the number of `B`-smooth integers in `[1, X]`, i.e. de Bruijn's `ψ(X, B)`.
* `Lfun a c x = exp (c (log x)^a (log log x)^(1-a))`, the `L`-notation `L_x[a, c]`.
* The base-`m` number field sieve: `normF n m d a b = Σ_{i ≤ d} c_i a^i b^(d-i)`, where
  `c_i` is the `i`-th base-`m` digit of `n` (so `normF n m d m 1 = n` once `n < m^(d+1)`),
  the sieve region `region U = [-U, U] × [1, U]`, the relation set, the size bound `Xbound`,
  and the parameter choices `nfsDegree`, `nfsBase`, `nfsBound`.
-/

namespace CitySieve

open Real

/-- Number of elements of a finite type satisfying `E`. -/
noncomputable def count {α : Type*} [Fintype α] (E : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter E).card

/-- `q` is a nonzero integer all of whose prime factors lie in the factor base `P`.
(The sign of `q` is unrestricted.) -/
def SmoothOver (P : Finset ℕ) (q : ℤ) : Prop :=
  q ≠ 0 ∧ ∀ p ∈ q.natAbs.primeFactors, p ∈ P

/-- `z` is a nonzero `B`-smooth integer: every prime factor of `|z|` is at most `B`. -/
def IsSmooth (B : ℕ) (z : ℤ) : Prop :=
  z ≠ 0 ∧ ∀ p ∈ z.natAbs.primeFactors, p ≤ B

/-- de Bruijn's function `ψ(X, B)`: the number of `B`-smooth integers `k` with `1 ≤ k ≤ X`. -/
def psi (X B : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun k => ∀ p ∈ k.primeFactors, p ≤ B).card

/-- The Canfield–Erdős–Pomerance shape `u^(-u(1+δ))` with `u = log X / log B`. -/
noncomputable def smoothProb (X B : ℕ) (δ : ℝ) : ℝ :=
  let u := Real.log X / Real.log B
  u ^ (-(u * (1 + δ)))

/-- The `L`-notation `L_x[a, c] = exp (c (log x)^a (log log x)^(1-a))`. -/
noncomputable def Lfun (a c x : ℝ) : ℝ :=
  Real.exp (c * Real.log x ^ a * Real.log (Real.log x) ^ (1 - a))

/-- The `i`-th base-`m` digit of `n` (`0` past the last digit). -/
def digit (n m i : ℕ) : ℕ := (Nat.digits m n).getD i 0

/-- Homogenized base-`m` polynomial of degree `d`:
`F(a, b) = Σ_{i ≤ d} c_i a^i b^(d-i)` with `c_i = digit n m i`. Up to the sign convention
`a - bθ` versus `a + bθ` it is the algebraic norm side of the number field sieve. -/
def normF (n m d : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (digit n m i : ℤ) * a ^ i * b ^ (d - i)

/-- The sieve region `{(a, b) : |a| ≤ U, 1 ≤ b ≤ U}`. -/
noncomputable def region (U : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(U : ℤ)) U ×ˢ Finset.Icc (1 : ℤ) U

/-- Relations of the base-`m` sieve: pairs in the region for which both the rational value
`a - b m` and the algebraic value `F(a, b)` are `B`-smooth. -/
noncomputable def relations (n m d U B : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (region U).filter fun ab =>
    IsSmooth B (ab.1 - ab.2 * m) ∧ IsSmooth B (normF n m d ab.1 ab.2)

/-- Size bound `2 (d+1) m² U^(d+1)` for `|(a - b m) F(a, b)|` over the region. -/
def Xbound (m d U : ℕ) : ℕ := 2 * (d + 1) * m ^ 2 * U ^ (d + 1)

/-- The optimal smoothness constant `β = (8/9)^(1/3)`. -/
noncomputable def nfsBeta : ℝ := (8 / 9 : ℝ) ^ (1 / 3 : ℝ)

/-- Degree choice `d = ⌈(3 log n / log log n)^(1/3)⌉`. -/
noncomputable def nfsDegree (n : ℕ) : ℕ :=
  ⌈(3 * Real.log n / Real.log (Real.log n)) ^ (1 / 3 : ℝ)⌉₊

/-- Base choice `m = ⌊n^(1/d)⌋`. -/
noncomputable def nfsBase (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (1 / (nfsDegree n : ℝ))⌋₊

/-- Smoothness and sieve bound `⌈L_n[1/3, β]⌉`. -/
noncomputable def nfsBound (β : ℝ) (n : ℕ) : ℕ :=
  ⌈Lfun (1 / 3) β n⌉₊

end CitySieve


