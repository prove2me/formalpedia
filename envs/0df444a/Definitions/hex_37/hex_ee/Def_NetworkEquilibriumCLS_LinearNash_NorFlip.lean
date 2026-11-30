-- Prove2me | Definitions.hex_37.hex_ee.Def_NetworkEquilibriumCLS_LinearNash_NorFlip
-- name    : NetworkEquilibriumCLS_LinearNash_NorFlip
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:34:05.745355+00:00
-- url     : https://prove2.me/theorems/37ee224e-4ce9-50d8-b96a-9dcce76c3037
-- title:
--   Circuit-Flip for NOR circuits in Tscheuschner's normal form
-- statement:
--   A **normal-form NOR circuit** $D$ has $n$ inputs $X_1,\dots,X_n$, $m$ output bits and gates $G_1,\dots,G_N$. Every gate is a fan-in-two NOR gate: $G_i=\neg(I_1(G_i)\vee I_2(G_i))$, where each input reference is either a gate $G_r$ ($1\le r\le N$) or an input $X_k$ (encoded as the reference $N+k$). For an input $x\in\{0,1\}^n$ write $G_i(x)$ for the value of gate $G_i$.
--
--   The circuit is **well formed** (`NorCkt.WF`) if it satisfies the syntactic assumptions 1, 4 and 5 of the proof of Theorem 4.4.2 (p.98 of the dissertation):
--
--   1. $2m+3n\le N$;
--   2. every gate $G_i$ with $i\le N-n$ reads two gates $G_r$ with $i<r\le N$ (topological order, no input read directly);
--   3. the gate $G_{N-n+k}$ reads $X_k$ twice ($1\le k\le n$), so $G_{N-n+k}(x)=\neg x_k$.
--
--   It satisfies the **specification** (`NorCkt.Spec`, assumptions 2 and 3 of p.98) if for every $x\in\{0,1\}^n$:
--
--   1. $G_{m+i}(x)=\neg G_i(x)$ for $1\le i\le m$;
--   2. the two blocks $w_1(x)=(G_{2m+1}(x),\dots,G_{2m+n}(x))$ and $w_2(x)=(G_{2m+n+1}(x),\dots,G_{2m+2n}(x))$ coincide;
--   3. either $w_1(x)=x$ and no one-bit flip of $x$ increases the value, or $w_1(x)$ is a one-bit flip of $x$ with strictly larger value.
--
--   Here the value of $x$ is the binary number
--   $$D(x)=\sum_{i=0}^{m-1}2^{i}\,G_{i+1}(x),$$
--   so $G_m$ is the most significant output bit.
--
--   **Circuit-Flip for normal-form NOR circuits** (`norFlipSearch`) takes as instance the code `encNor D` of a well-formed circuit satisfying the specification. An answer is an input $s$ of length $n$ such that $D(s')\le D(s)$ for every $s'$ obtained from $s$ by flipping one bit.
--
--   This is exactly the instance class on which the reduction of Theorem 4.4.2 to Local Max-Cut operates. It isolates that reduction from the routine normalization of arbitrary circuits.
--
--   **Formalization Note** Gate values are computed by a fuel-bounded recursion (`NorCkt.gv`); fuel $N+1$ is enough for well-formed circuits. A reference out of range reads `false`. The code `encNor D` lists $n$, $m$ and the input pairs of $G_1,\dots,G_N$ as self-delimiting binary naturals.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Definition 4.4.1 (CIRCUIT FLIP) and the five without-loss-of-generality assumptions in the proof of Theorem 4.4.2, printed p.98 (PDF p.108)

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding
import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip

namespace NetworkEquilibriumCLS.LinearNash

/-- A NOR circuit in the normal form of Tscheuschner's Completeness Theorem (dissertation
"The Complexity of Local Max-Cut", Paderborn 2012, proof of Theorem 4.4.2, p.98).
`n` inputs `X₁,…,Xₙ`, `m` output bits, gates `G₁,…,G_N` with `N = gates.length`; gate `Gᵢ`
is the NOR of the two wires `gates[i-1] = (I₁(Gᵢ), I₂(Gᵢ))`, where a reference `r` with
`1 ≤ r ≤ N` names gate `G_r` and `r = N + k` (`1 ≤ k ≤ n`) names the input `X_k`. -/
structure NorCkt where
  n : ℕ
  m : ℕ
  gates : List (ℕ × ℕ)

namespace NorCkt

/-- Number of gates. -/
def N (D : NorCkt) : ℕ := D.gates.length

/-- Input references of gate `i` (1-based). -/
def inp (D : NorCkt) (i : ℕ) : ℕ × ℕ := D.gates.getD (i - 1) (0, 0)

/-- Gate values with fuel `k`: `gv D x k i` is the value of gate `i` on input `x`
(input `X_k` is `x.getD (k-1) false`). Fuel `D.N + 1` suffices for well-formed circuits. -/
def gv (D : NorCkt) (x : List Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, i =>
      let a := (D.inp i).1
      let b := (D.inp i).2
      !((if a ≤ D.N then gv D x k a else x.getD (a - D.N - 1) false) ||
        (if b ≤ D.N then gv D x k b else x.getD (b - D.N - 1) false))

/-- The value of gate `Gᵢ` on input `x`. -/
def val (D : NorCkt) (x : List Bool) (i : ℕ) : Bool := D.gv x (D.N + 1) i

/-- The circuit value `Σ_{i<m} 2^i·G_{i+1}(x)` (`G_m` most significant). -/
def value (D : NorCkt) (x : List Bool) : ℕ :=
  bitsVal ((List.range D.m).map (fun i => D.val x (i + 1)))

/-- The better-neighbour vectors computed by `G_{2m+1..2m+n}` and `G_{2m+n+1..2m+2n}`. -/
def nb1 (D : NorCkt) (x : List Bool) : List Bool :=
  (List.range D.n).map (fun k => D.val x (2 * D.m + 1 + k))

def nb2 (D : NorCkt) (x : List Bool) : List Bool :=
  (List.range D.n).map (fun k => D.val x (2 * D.m + D.n + 1 + k))

/-- Syntactic normal form (assumptions 1, 4, 5 of the proof of Theorem 4.4.2, p.98): the
first `2m+2n` gates are distinct from the `n` input-copy gates; every gate `Gᵢ` with
`i ≤ N - n` reads two gates of larger index; the gate `G_{N-n+k}` reads `X_k` twice. -/
def WF (D : NorCkt) : Prop :=
  2 * D.m + 3 * D.n ≤ D.N ∧
  (∀ i, 1 ≤ i → i ≤ D.N - D.n → i < (D.inp i).1 ∧ (D.inp i).1 ≤ D.N ∧
      i < (D.inp i).2 ∧ (D.inp i).2 ≤ D.N) ∧
  (∀ k, 1 ≤ k → k ≤ D.n → D.inp (D.N - D.n + k) = (D.N + k, D.N + k))

/-- Semantic normal form (assumptions 2, 3 of the proof of Theorem 4.4.2, p.98): on every
input `x` of length `n`, `G_{m+i}` is the negation of `G_i`, both better-neighbour blocks agree,
and they return a strictly improving one-bit flip of `x` if one exists and `x` itself otherwise. -/
def Spec (D : NorCkt) : Prop :=
  ∀ x : List Bool, x.length = D.n →
    (∀ i, 1 ≤ i → i ≤ D.m → D.val x (D.m + i) = !D.val x i) ∧
    D.nb2 x = D.nb1 x ∧
    ((D.nb1 x = x ∧ ∀ j < D.n, D.value (flipBit x j) ≤ D.value x) ∨
     (∃ j < D.n, D.nb1 x = flipBit x j ∧ D.value x < D.value (flipBit x j)))

end NorCkt

/-- Encoding of a normal-form NOR circuit. -/
def encNor (D : NorCkt) : List Bool :=
  encNat D.n ++ encNat D.m ++ encList (fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) D.gates

/-- **Circuit-Flip for normal-form NOR circuits**: an instance is the code of a circuit in the
normal form of Tscheuschner's Theorem 4.4.2 (p.98); an answer is an input `s` of length `n`
whose value is at least the value of every one-bit flip of `s`. -/
def norFlipSearch : TetrisHard.Rows.SearchProblem where
  valid x := ∃ D : NorCkt, D.WF ∧ D.Spec ∧ x = encNor D
  answer x s := ∃ D : NorCkt, D.WF ∧ D.Spec ∧ x = encNor D ∧ s.length = D.n ∧
    ∀ j < D.n, D.value (flipBit s j) ≤ D.value s

end NetworkEquilibriumCLS.LinearNash


