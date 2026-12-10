-- Prove2me | Definitions.hex_42.hex_01.Def_OptShuffle
-- name    : OptShuffle
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-09T21:58:42.546805+00:00
-- url     : https://prove2.me/theorems/4201c64e-2144-50e4-a001-4f22c61479dc
-- title:
--   Interspersing and oblivious random permutation: block permutations and circuit output
-- statement:
--   Definitions for Section 6 of OptORAMa, in the oblivious-circuit model of `Definitions.Def_OblivCircuit` (memory $\mathbb N\to\{0,\dots,2^w-1\}$; a circuit is a fixed list of gates, each touching a fixed list of distinct cells, drawing one uniform value from $\{0,\dots,m-1\}$ and rewriting the touched cells; records of $s$ words stored row by row from address $0$).
--
--   1. **Block permutation.** For $\pi_0\in S_{n_0}$ and $\pi_1\in S_{n_1}$, $\pi_0\oplus\pi_1\in S_{n_0+n_1}$ maps $i<n_0$ to $\pi_0(i)$ and $n_0+j$ to $n_0+\pi_1(j)$.
--   2. **Multi-block permutation.** For block lengths $n_0,\dots,n_{k-1}$ and $\pi_i\in S_{n_i}$, the permutation of $\{0,\dots,N-1\}$, $N=\sum_i n_i$, mapping $\sum_{l<i}n_l+j$ to $\sum_{l<i}n_l+\pi_i(j)$ (block $0$ first).
--   3. **Output.** For a circuit $c$, tape $t$ and an array $x$ of $n$ records, $\mathrm{out}_c(t,x)$ is the array of the first $n$ records (addresses $0,\dots,sn-1$, same layout) of the memory obtained by running $c$ with tape $t$ on the memory holding $x$ and zeros elsewhere.
--
--   With $(x\circ\sigma)_i=x_{\sigma(i)}$, the input $x\circ(\pi_0\oplus\pi_1)$ is $x$ with each of its two parts shuffled within itself; this models the paper's input assumption "each part is randomly shuffled" (footnote 18).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892 (Nov 2020 version), Section 6 (Algorithms 6.1, 6.4, 6.6, Functionality 6.2) and Appendix C.2, footnote 18.

import Mathlib
import Definitions.hex_50.hex_15.Def_OptCompact

/-!
# Interspersing shuffled arrays and perfect oblivious random permutation (OptORAMa, Section 6)

Definitions for the statements of Asharov, Komargodski, Lin, Nayak, Peserico, Shi,
*OptORAMa: Optimal Oblivious RAM* (eprint 2018/892), Section 6 (Claims 6.3, 6.5, 6.7) and
Theorem 4.6, in the oblivious-circuit model of `Definitions.Def_OblivCircuit`.

A randomized oblivious circuit touches fixed cells, so its access pattern is independent of the
input and of its coins: obliviousness is automatic, and the statements only concern the output
distribution. An **input assumption** "the array is randomly shuffled" is modelled, as in the
paper, by first applying a uniformly random permutation (independent of the circuit's coins) to
the input.
-/

namespace OptShuffle

open OblivCircuit

/-- The permutation of `Fin (n₀ + n₁)` acting as `π₀` on the first `n₀` positions and as `π₁` on
the last `n₁` positions. -/
def blockPerm {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁)) :
    Equiv.Perm (Fin (n₀ + n₁)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr π₀ π₁).trans finSumFinEquiv)

/-- The permutation of `Fin (∑ i, ns i)` acting on the `i`-th block (of length `ns i`) as
`π i`. -/
def multiBlockPerm {k : ℕ} (ns : Fin k → ℕ) (π : (i : Fin k) → Equiv.Perm (Fin (ns i))) :
    Equiv.Perm (Fin (∑ i, ns i)) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight π).trans finSigmaFinEquiv)

/-- Output of a circuit run on `n` records of `s` words: the first `n` records of the final
memory. -/
noncomputable def output {w s n : ℕ} (c : Circuit (Word w)) (t : c.Tape) (x : Fin n → Rec w s) :
    Fin n → Rec w s :=
  readRecs w s n 0 (c.run t (loadRecs x))

end OptShuffle


