-- Prove2me | Definitions.hex_07.hex_36.Def_RecoveryStorage3SUM_FNLayout
-- name    : RecoveryStorage3SUM_FNLayout
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:00.021688+00:00
-- url     : https://prove2.me/theorems/07360bf9-6db3-4875-bace-cac56592a74d
-- title:
--   Stored layout of the rainbow-table inverter
-- statement:
--   The word layout of the string stored by the rainbow-table inverter `RecoveryStorage3SUM_FN`.
--
--   **Header.** The stored words begin with $[\rho, N, P, \ell, m, t]$. The flag $\rho$ is $1$ in the rainbow regime and $0$ in the table regime.
--
--   **Rainbow regime.** After the header come the hash pairs $a_{i,j}, b_{i,j}$ of every table $i<\ell$ and column $j<t$, with the pair $(i,j)$ at offset $6+2(it+j)$. Then come the chain pairs (end, start) of each table, sorted lexicographically, with chain $u$ of table $i$ at offset $6+2\ell t+2(im+u)$.
--
--   **Table regime.** After the header come the answers to $y=0,\dots,N-1$. The entry for $y$ is the least preimage of $y$, or $-1$ for $\bot$.
--
--   A halted memory *stores* a word list $ws$ when cell $0$ holds the bit length $|ws|\cdot w$ and cell $a+1$ holds the $a$-th word, for every $a<|ws|$.
--
--   This layout is the interface between the preprocessing and the query programs of Lemma 2.3.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_53.hex_30.Def_RecoveryStorage3SUM_FN

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open RecoveryStorage3SUM.Rainbow

/-- Lexicographic order on `(end, start)` pairs. -/
def pairLe (x y : ℤ × ℤ) : Bool := x.1 < y.1 || (x.1 = y.1 && x.2 ≤ y.2)

/-- The `(end, start)` pairs of the chains of table `i`, sorted lexicographically. -/
def tablePairs (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) : List (ℤ × ℤ) :=
  ((List.finRange pr.m).map fun u =>
      ((chainEnd pr.P (gExt N f) (hashes pr dr i) (starts pr dr i u) : ℤ),
        (starts pr dr i u : ℤ))).mergeSort pairLe

/-- The stored words. Header `[regime, N, P, ℓ, m, t]` (regime `1` for rainbow tables, `0` for the
full table). Rainbow regime: the hash pairs `a, b` of table `i`, column `j` at position
`6 + 2(i t + j)`, then the sorted `(end, start)` pairs of table `i` at `6 + 2ℓt + 2(i m + u)`.
Table regime: the answer to `y` at position `6 + y` (`-1` for `⊥`). -/
def storedList (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ) : List ℤ :=
  let pr := params N T D f
  if rainbowRegime pr then
    [1, (N : ℤ), (pr.P : ℤ), (pr.ell : ℤ), (pr.m : ℤ), (pr.t : ℤ)] ++
      ((List.range pr.ell).flatMap fun i => (List.finRange pr.t).flatMap fun j =>
        [((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ)]) ++
      ((List.range pr.ell).flatMap fun i => (tablePairs N f pr dr i).flatMap fun x => [x.1, x.2])
  else
    [0, (N : ℤ), (pr.P : ℤ), (pr.ell : ℤ), (pr.m : ℤ), (pr.t : ℤ)] ++
      (List.range N).map fun y => match tableQuery N f y with
        | some x => (x : ℤ)
        | none => -1

/-- A halted preprocessing memory stores exactly the words `ws`: cell `0` holds the bit length
`|ws| · w` and cell `a + 1` holds the `a`-th word. -/
def StoredAs {w : ℕ} (ws : List ℤ) (mP : ℤ → BitVec w) : Prop :=
  (mP 0).toNat = ws.length * w ∧ ∀ a < ws.length, mP ((a : ℤ) + 1) = BitVec.ofInt w (ws.getD a 0)

end RecoveryStorage3SUM.FN


