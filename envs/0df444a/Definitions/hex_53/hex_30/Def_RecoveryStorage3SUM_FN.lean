-- Prove2me | Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN
-- name    : RecoveryStorage3SUM_FN
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:29.249573+00:00
-- url     : https://prove2.me/theorems/5330ccc6-7495-4bc9-adae-515c3dd141e7
-- title:
--   A Fiat–Naor inverter with rainbow tables: parameters and query
-- statement:
--   A concrete Fiat–Naor-type inverter for a map $f:[N]\to[N]$, specified by pure functions of $f$, the query budget $T$, a failure exponent $D$, and the coin values.
--
--   **Parameters.** Let $P$ be the least prime with $P\ge N$, and let $g$ be $f$ extended by the identity on $[N,P)$. Write $Q=|\{(u,v)\in[P]^2:g(u)=g(v)\}|$ and $\lambda=D(\lfloor\log_2(N+2)\rfloor+1)$. Set
--
--   $$M_0=\Big\lfloor\frac{P^2}{32Q}\Big\rfloor,\qquad t=\Big\lfloor\sqrt{\lfloor TP/(Q\lambda)\rfloor}\Big\rfloor,\qquad m=\lfloor M_0/t\rfloor,\qquad \ell=\Big\lceil\frac{8P\lambda}{mt}\Big\rceil .$$
--
--   **Rainbow regime** ($1\le M_0$ and $1\le t\le M_0$). Draw $\ell(m+2t)$ coins, each uniform in $[P]$. Table $i$ takes $m$ start points and $t$ column hashes $x\mapsto(a_jg(x)+b_j)\bmod P$ from consecutive blocks of coins.
--
--   A query $y$ scans tables $i<\ell$ and columns $j<t$ in order:
--
--   1. Walk from $(a_jy+b_j)\bmod P$ to the end of the chain.
--   2. Among the chains of table $i$ with that end, take the least start point and walk it to column $j$.
--   3. If the resulting point $x$ satisfies $x<N$ and $f(x)=y$, answer $x$.
--
--   If no table and column gives a preimage, the answer is $\bot$.
--
--   **Table regime** (otherwise). The answer to $y$ is the least preimage of $y$ in $[N]$, or $\bot$ if there is none.
--
--   These definitions specify the data structure behind Lemma 2.3. Its success probability, its parameter bounds, and its word-RAM implementation are stated as separate theorems.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; Fiat–Naor, SIAM J. Comput. 29(3), 1999, https://doi.org/10.1137/S0097539795280512

import Mathlib
import Definitions.hex_d1.hex_2b.Def_RecoveryStorage3SUM_Rainbow

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open RecoveryStorage3SUM.Rainbow

/-- The least prime `P ≥ N`. -/
def primeAbove (N : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes N)

/-- `f` on `[N]`, extended by the identity on `[N, P)`. -/
def gExt (N : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ := if x < N then f x else x

/-- The logarithmic factor `λ = D (⌊log₂ (N + 2)⌋ + 1)`. -/
def lam (D N : ℕ) : ℕ := D * (Nat.log 2 (N + 2) + 1)

/-- The target product `M₀ = ⌊P² / (32 Q)⌋` of chain count and chain length. -/
def prodTarget (P Q : ℕ) : ℕ := P ^ 2 / (32 * Q)

/-- The chain length `t = ⌊√(T P / (Q λ))⌋`. -/
def chainLen (P Q T l : ℕ) : ℕ := Nat.sqrt (T * P / (Q * l))

/-- The parameters `(P, Q, λ, M₀, t, m, ℓ)` of the inverter for `f` on `[N]`, query budget `T` and
failure exponent `D`: `m = ⌊M₀ / t⌋` chains per table and `ℓ = ⌈8 P λ / (m t)⌉` tables. -/
structure Params where
  P : ℕ
  Q : ℕ
  l : ℕ
  M0 : ℕ
  t : ℕ
  m : ℕ
  ell : ℕ

/-- The parameters for `f` on `[N]`, budget `T`, exponent `D`. -/
def params (N T D : ℕ) (f : ℕ → ℕ) : Params :=
  let P := primeAbove N
  let Q := collCount P (gExt N f)
  let l := lam D N
  let M0 := prodTarget P Q
  let t := chainLen P Q T l
  let m := M0 / t
  let ell := (8 * P * l + m * t - 1) / (m * t)
  ⟨P, Q, l, M0, t, m, ell⟩

/-- Rainbow tables are used when `1 ≤ M₀` and `1 ≤ t ≤ M₀`; otherwise a full inverse table. -/
def rainbowRegime (pr : Params) : Prop := 1 ≤ pr.M0 ∧ 1 ≤ pr.t ∧ pr.t ≤ pr.M0

instance (pr : Params) : Decidable (rainbowRegime pr) := by
  unfold rainbowRegime; infer_instance

/-- The number of coins per table: `m` start points and `t` hash pairs. -/
def blockLen (pr : Params) : ℕ := pr.m + 2 * pr.t

/-- The number of coins drawn: `ℓ (m + 2t)` in the rainbow regime, else `0`. All have bound `P`. -/
def numCoins (pr : Params) : ℕ := if rainbowRegime pr then pr.ell * blockLen pr else 0

/-- The start points of table `i`, read from the coin values `dr`. -/
def starts (pr : Params) (dr : ℕ → ℕ) (i : ℕ) : Fin pr.m → ℕ :=
  fun u => dr (i * blockLen pr + u)

/-- The hash pairs of table `i`, read from the coin values `dr`. -/
def hashes (pr : Params) (dr : ℕ → ℕ) (i : ℕ) : Fin pr.t → ℕ × ℕ :=
  fun j => (dr (i * blockLen pr + pr.m + 2 * j), dr (i * blockLen pr + pr.m + 2 * j + 1))

/-- Apply the steps of columns `a, a+1, …, b-1` to `u`. -/
def walk (P : ℕ) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (a : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u => let v := walk P g hs a k u
      if h : a + k < t then hstep P g (hs ⟨a + k, h⟩) v else v

/-- The query of one table at column `j`: from `u = (a_j y + b_j) mod P` walk to the end `e`, take the least
start among chains ending at `e` (the first entry of the sorted table with end `e`), walk it to
column `j`, and return that point if it is a preimage of `y` in `[N]`. -/
def colQuery (N : ℕ) (f : ℕ → ℕ) (P : ℕ) {m t : ℕ} (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ) (y : ℕ)
    (j : Fin t) : Option ℕ :=
  let g := gExt N f
  let e := walk P g hs (j + 1) (t - (j + 1)) (((hs j).1 * y + (hs j).2) % P)
  let cands := (Finset.univ.filter fun i : Fin m => chainEnd P g hs (s i) = e).image s
  if h : cands.Nonempty then
    let x := walk P g hs 0 j (cands.min' h)
    if x < N ∧ f x = y then some x else none
  else none

/-- The first answer over tables `i < ℓ` and columns `j < t` in lexicographic order. -/
def rainbowQuery (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (y : ℕ) : Option ℕ :=
  ((List.range pr.ell).flatMap fun i =>
      (List.finRange pr.t).filterMap fun j => colQuery N f pr.P (starts pr dr i) (hashes pr dr i) y j).head?

/-- The full-table answer: the least preimage of `y` in `[N]`, or `⊥`. -/
def tableQuery (N : ℕ) (f : ℕ → ℕ) (y : ℕ) : Option ℕ :=
  ((List.range N).filter fun x => f x = y).head?

/-- The inverter's answer to `y`, given the coin values `dr`. -/
def fnQuery (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) (y : ℕ) : Option ℕ :=
  if rainbowRegime (params N T D f) then rainbowQuery N f (params N T D f) dr y else tableQuery N f y

end RecoveryStorage3SUM.FN


