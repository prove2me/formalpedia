-- Prove2me | Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator
-- name    : SparseRatInterp_Generator
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:35:13.389508+00:00
-- url     : https://prove2.me/theorems/291fc94f-84d7-58ec-ad03-a2283f91cad5
-- title:
--   The Klivans–Spielman generator $G^{KS}_{(m)}$, the generator $G_{(m)}$, the revived generators $G_{(m,i)}=\widehat R_i$ and the hybrids $H_i$, $R_i$
-- statement:
--   Let $F$ be a field, $m\ge1$, $q$ a prime in $[m,2m]$, and $\alpha_1,\dots,\alpha_m$, $\beta_1,\dots,\beta_n$, $\gamma_1,\dots,\gamma_n\in F$ three families of distinct elements with Lagrange interpolation polynomials $A_i(y)$, $B_k(z)$, $C_k(v)$ (so $A_i(\alpha_j)=\delta_{ij}$, and similarly for $B$, $C$).
--
--   **KS generator (Definition 2.12).** `ksGen n m q α β k` is coordinate $k$ of the map $G^{KS}_{(m)}:F^4\to F^n$,
--
--   $$
--   G^{KS}_{(m)}(t,y,z,w)_k=\sum_{i=1}^{m}A_i(y)\,\bigl(1+B_k(z)(w-1)\bigr)\,t^{\,i^k \bmod q}.
--   $$
--
--   **The generator $G_{(m)}$ (Definition 2.15).** `gen n m q α β γ k` is coordinate $k$ of $G_{(m)}(t,y,z,w,u,v)=G^{KS}_{(m)}(t,y,z,w)+G^{SV}(u,v)$, where $G^{SV}(u,v)=(C_1(v)u,\dots,C_n(v)u)$ (`svGen`).
--
--   **Revived generators (eq. (3), (5)).** `revGen n m q α β i k` is coordinate $k$ of
--
--   $$
--   G_{(m,i)}=\bigl(G^{KS}_1,\dots,G^{KS}_{i-1},\,u,\,G^{KS}_{i+1},\dots,G^{KS}_n\bigr),
--   $$
--
--   the generator obtained from $G_{(m)}$ by $u\leftarrow u-G^{KS}_{(m)}(t,y,z,w)_i$, $v\leftarrow\gamma_i$. With the parameters of (4) it is the substitution $\widehat R_i(z,u)$ of (5).
--
--   **Parameters.** `ksM n s d` is $m=(nds)^2$ (Theorem 2.14, Lemma 2.16). `paramM n s d` is $m=(nDS)^2$ with $S=s^{2d}$, $D=2d^2$ (eq. (4)); for it $\Gamma=G^{KS}_{(m)}$. `paramDelta n s d` is $\delta=(3m+n)nd$ for this $m$ (Corollary 4.3).
--
--   **Hybrids (eq. (6), (7)).** With $y$ and $z$ two independent copies of the four seed variables, `hybH n m q α β i k` is coordinate $k$ of $H_i(y,z)=(\Gamma_1(y),\dots,\Gamma_i(y),\Gamma_{i+1}(z),\dots,\Gamma_n(z))$, $0\le i\le n$, and `hybR n m q α β i k` is coordinate $k$ of $R_i(y,z,u)=(\Gamma_1(y),\dots,\Gamma_{i-1}(y),u,\Gamma_{i+1}(z),\dots,\Gamma_n(z))$.
--
--   **The choices of the algorithms.** `ksPrime m` is the least prime $q\ge m$. For an enumeration $e:\mathbb N\to F$ of field elements, `ksGenE e n m`, `genE e n m`, `revGenE e n m i`, `hybRE e n m i` are the generators above with $q=$ `ksPrime m` and $\alpha_i=e(i-1)$, $\beta_k=\gamma_k=e(k-1)$.
--
--   **Formalization Note** Indices start at $0$: coordinate `k : Fin n` is the paper's coordinate $k+1$ and `i : Fin m` is the paper's $i+1$, so the exponent of $t$ is `(i+1)^(k+1) % q`. The seed variables $(t,y,z,w)$ are the variables $0,1,2,3$ of `MvPolynomial (Fin 4) F`, and $(u,v)$ are $4,5$ for `gen`. `revGen` and `hybR` take values in `Polynomial` over the seed ring, the polynomial variable being $u$: $\deg_u$ is `natDegree` and "in $F(\text{seed})[u]$" is the base change to the fraction field. For the hybrids the seed ring is `MvPolynomial (Fin 8) F` with $y$ the variables $0,\dots,3$ and $z$ the variables $4,\dots,7$. That $q$ is a prime in $[m,2m]$ and that the nodes are distinct are hypotheses of the statements, not part of the definitions; for $m\ge1$ `ksPrime m` lies in $[m,2m]$ by Bertrand's postulate.
-- source:
--   A. Chuyoon, A. Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569 (manuscript sha256 c9be1048…a1d; first version ECCC TR26-108), §2.3 pp. 9–10 (Definitions 2.6, 2.12, 2.15, eq. (3)), eqs. (4), (5), (6), (7) p. 12

import Mathlib

set_option autoImplicit false

/-!
# The Klivans–Spielman generator, the generator `G_{(m)}`, revived and hybrid generators

A. Chuyoon, A. Shpilka, *Factoring Products of Sparse Irreducibles of Bounded Individual Degree via
Rational Interpolation*, STOC 2027 submission #569: §2.3 (pp. 9–10, Definitions 2.6, 2.12, 2.15 and
equation (3)), equations (4), (5) (p. 12) and (6), (7) (p. 12).

"For a positive integer `m`, let `q` be a prime in `[m, 2m]`, and fix sets `A = {α_1, …, α_m}`,
`B = {β_1, …, β_n}`, `C = {γ_1, …, γ_n} ⊆ F` of distinct field elements. Let `{A_i(y)}` be the
Lagrange interpolation polynomials for `A`, and similarly `{B_i(z)}` for `B` and `{C_i(v)}` for
`C`."

**Formalization Note.**
* The prime `q` and the nodes `α : Fin m → F`, `β, γ : Fin n → F` are explicit arguments; that `q`
  is a prime in `[m, 2m]` and that the nodes are distinct are hypotheses of the statements. The
  Lagrange interpolation polynomials (Definition 2.6) are Mathlib's `Lagrange.basis`.
* Indices start at `0`: coordinate `k : Fin n` is the paper's coordinate `k + 1` and the summation
  index `i : Fin m` is the paper's `i + 1`, so the exponent of `t` is `(i + 1)^(k + 1) mod q`.
* Seed variables: `(t, y, z, w)` are the variables `0, 1, 2, 3` of `F[X_0, …, X_3]`; for `G_{(m)}`
  the further variables `(u, v)` are `4, 5`.
* The revived generator `G_{(m,i)}` of (3) (which is `R̂_i` of (5)) and the hybrid `R_i` of (7)
  contain exactly one coordinate equal to the fresh variable `u`. They are written as maps into
  `F[seed][u]` (`Polynomial` over the seed ring), so that `deg_u` is `natDegree` and "in
  `F(seed)[u]`" is the base change to the fraction field of the seed ring.
* For the hybrids, the seed tuple `(y, z)` consists of the variables `0, …, 3` (the copy `y`) and
  `4, …, 7` (the copy `z`) of `F[X_0, …, X_7]`.
-/

namespace SparseRatInterp

open MvPolynomial

/-- Coordinate `k` of the Klivans–Spielman generator `G^{KS}_{(m)}(t, y, z, w)`
(Definition 2.12): `Σ_{i=1}^{m} A_i(y) (1 + B_k(z)(w − 1)) t^{i^k mod q}`. -/
noncomputable def ksGen {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β : Fin n → F)
    (k : Fin n) : MvPolynomial (Fin 4) F :=
  ∑ i : Fin m,
    Polynomial.aeval (X 1 : MvPolynomial (Fin 4) F) (Lagrange.basis Finset.univ α i) *
      (1 + Polynomial.aeval (X 2 : MvPolynomial (Fin 4) F) (Lagrange.basis Finset.univ β k) *
        (X 3 - 1)) *
      X 0 ^ (((i : ℕ) + 1) ^ ((k : ℕ) + 1) % q)

/-- Coordinate `k` of `G^{SV}(u, v) = (C_1(v) u, …, C_n(v) u)` (p. 10), with `u, v` the variables
`4, 5`. -/
noncomputable def svGen {F : Type*} [Field F] (n : ℕ) (γ : Fin n → F) (k : Fin n) :
    MvPolynomial (Fin 6) F :=
  Polynomial.aeval (X 5 : MvPolynomial (Fin 6) F) (Lagrange.basis Finset.univ γ k) * X 4

/-- Coordinate `k` of the generator `G_{(m)}(t, y, z, w, u, v) = G^{KS}_{(m)}(t, y, z, w) +
G^{SV}(u, v)` (Definition 2.15). -/
noncomputable def gen {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β γ : Fin n → F)
    (k : Fin n) : MvPolynomial (Fin 6) F :=
  rename (Fin.castLE (by norm_num : 4 ≤ 6)) (ksGen n m q α β k) + svGen n γ k

/-- Coordinate `k` of the `i`-th revived generator `G_{(m,i)}` of (3): the coordinates of
`G^{KS}_{(m)}` with coordinate `i` replaced by the variable `u`. With the parameters of (4) this is
the substitution `R̂_i(z, u)` of (5). -/
noncomputable def revGen {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β : Fin n → F)
    (i k : Fin n) : Polynomial (MvPolynomial (Fin 4) F) :=
  if k = i then Polynomial.X else Polynomial.C (ksGen n m q α β k)

/-- `Γ_k(y)`: coordinate `k` of the KS generator in the first copy `y` (variables `0, …, 3`) of the
seed variables of `F[X_0, …, X_7]`. -/
noncomputable def ksY {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β : Fin n → F)
    (k : Fin n) : MvPolynomial (Fin 8) F :=
  rename (Fin.castLE (by norm_num : 4 ≤ 8)) (ksGen n m q α β k)

/-- `Γ_k(z)`: coordinate `k` of the KS generator in the second copy `z` (variables `4, …, 7`). -/
noncomputable def ksZ {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β : Fin n → F)
    (k : Fin n) : MvPolynomial (Fin 8) F :=
  rename (Fin.natAdd 4 : Fin 4 → Fin (4 + 4)) (ksGen n m q α β k)

/-- Coordinate `k` of the hybrid generator `H_i(y, z) = (Γ_1(y), …, Γ_i(y), Γ_{i+1}(z), …,
Γ_n(z))` of (6), `0 ≤ i ≤ n`: the first `i` coordinates use `y`, the others `z`. -/
noncomputable def hybH {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β : Fin n → F)
    (i : ℕ) (k : Fin n) : MvPolynomial (Fin 8) F :=
  if (k : ℕ) < i then ksY n m q α β k else ksZ n m q α β k

/-- Coordinate `k` of the hybrid `R_i(y, z, u) = (Γ_1(y), …, Γ_{i−1}(y), u, Γ_{i+1}(z), …,
Γ_n(z))` of (7), for the coordinate `i : Fin n` (the paper's `i + 1`). -/
noncomputable def hybR {F : Type*} [Field F] (n m q : ℕ) (α : Fin m → F) (β : Fin n → F)
    (i k : Fin n) : Polynomial (MvPolynomial (Fin 8) F) :=
  if k < i then Polynomial.C (ksY n m q α β k)
  else if k = i then Polynomial.X
  else Polynomial.C (ksZ n m q α β k)

/-- The parameter `m = (n d s)^2` of Theorem 2.14 and Lemma 2.16. -/
def ksM (n s d : ℕ) : ℕ := (n * d * s) ^ 2

/-- The parameter `m = (n D S)^2` of (4), with `S = s^{2d}` and `D = 2 d^2`. -/
def paramM (n s d : ℕ) : ℕ := (n * (2 * d ^ 2) * s ^ (2 * d)) ^ 2

/-- The degree bound `δ = (3m + n) n d` of Corollary 4.3 and §4.1, for `m` as in (4). -/
def paramDelta (n s d : ℕ) : ℕ := (3 * paramM n s d + n) * n * d

/-- The least prime `q ≥ m`; for `m ≥ 1` it lies in `[m, 2m]` (Bertrand's postulate). This is the
prime used by the algorithms. -/
noncomputable def ksPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes m)

/-! ## The generators used by the algorithms

The algorithms fix `q` and the node sets once and for all: `q` is the least prime `≥ m`, and
`α_i`, `β_k`, `γ_k` are the first elements `e(0), e(1), …` of the machine's enumeration `e` of
field elements (`α_i = e(i − 1)`, `β_k = γ_k = e(k − 1)`), which are distinct as soon as the field
has more than `max(m, n)` elements. -/

/-- The KS generator `Γ = G^{KS}_{(m)}` with the choices of the algorithms. -/
noncomputable def ksGenE {F : Type*} [Field F] (e : ℕ → F) (n m : ℕ) (k : Fin n) :
    MvPolynomial (Fin 4) F :=
  ksGen n m (ksPrime m) (fun i : Fin m => e i) (fun j : Fin n => e j) k

/-- The generator `G_{(m)}` with the choices of the algorithms. -/
noncomputable def genE {F : Type*} [Field F] (e : ℕ → F) (n m : ℕ) (k : Fin n) :
    MvPolynomial (Fin 6) F :=
  gen n m (ksPrime m) (fun i : Fin m => e i) (fun j : Fin n => e j) (fun j : Fin n => e j) k

/-- The revived generator `G_{(m,i)}` (`R̂_i` of (5)) with the choices of the algorithms. -/
noncomputable def revGenE {F : Type*} [Field F] (e : ℕ → F) (n m : ℕ) (i k : Fin n) :
    Polynomial (MvPolynomial (Fin 4) F) :=
  revGen n m (ksPrime m) (fun i : Fin m => e i) (fun j : Fin n => e j) i k

/-- The hybrid `R_i(y, z, u)` of (7) with the choices of the algorithms. -/
noncomputable def hybRE {F : Type*} [Field F] (e : ℕ → F) (n m : ℕ) (i k : Fin n) :
    Polynomial (MvPolynomial (Fin 8) F) :=
  hybR n m (ksPrime m) (fun i : Fin m => e i) (fun j : Fin n => e j) i k

end SparseRatInterp


