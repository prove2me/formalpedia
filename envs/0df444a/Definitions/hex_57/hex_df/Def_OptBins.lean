-- Prove2me | Definitions.hex_57.hex_df.Def_OptBins
-- name    : OptBins
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-09T21:57:58.615573+00:00
-- url     : https://prove2.me/theorems/57df0aeb-5bc2-52d9-9fb5-670e1d9f914b
-- title:
--   Balls into bins and Cuckoo assignments (definitions)
-- statement:
--   For a throw $f:[n]\to[B]$ of $n$ balls into $B$ bins, $\mathrm{load}_f(j)=|\{i\in[n]:f(i)=j\}|$. For bin choices $u,v:[n]\to[m]$ and a stash bound $s$, $\mathrm{ValidCuckoo}(u,v,s)$ holds iff some $a:[n]\to[m]\cup\{\bot\}$ puts every ball in one of its two bins or in the stash ($\bot$), no two balls share a bin, and at most $s$ balls are in the stash (paper §4.5.1, correct Cuckoo assignment). For $f:[n]\to[2m]$, $\mathrm{lowLoads}_f$ and $\mathrm{highLoads}_f$ are the load vectors of bins $0,\dots,m-1$ and $m,\dots,2m-1$, and $\mathrm{lowCount}_f=|\{i:f(i)<m\}|$ (recursion of Algorithm 4.19). Probabilities are `OblivCircuit.uprob`, the uniform measure on a finite type (from the shared definition file `Def_OblivCircuit`).
-- source:
--   G. Asharov, I. Komargodski, W.-K. Lin, K. Nayak, E. Peserico, E. Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892, Sections 4.5.1 (Cuckoo assignment) and 4.7 (Algorithm 4.19, functionality F^throw-balls)

import Mathlib
import Definitions.hex_fb.hex_27.Def_OblivCircuit

/-!
# Balls into bins and Cuckoo assignments (OptORAMa, eprint 2018/892, Sections 4.5 and 4.7)

Pure combinatorial objects used by the probabilistic lemmas of the OptORAMa hash tables.

* `load f j` is the number of balls that the throw `f : Fin n → Fin B` puts into bin `j`.
* `ValidCuckoo u v s`: the balls `i : Fin n`, with bin choices `u i, v i : Fin m`, admit a
  correct Cuckoo assignment with stash size `s` (paper, §4.5.1): every ball goes to one of its
  two bins or to the stash (`none`), no bin receives two balls, and at most `s` balls are in
  the stash. The assignment depends only on the bin choices (the paper's "indiscrimination").
* `lowLoads`, `highLoads`: the load vectors of the first and second half of `m + m` bins
  (the recursion of `SampleBinLoad`, Algorithm 4.19).
* `lowCount f`: the number of balls landing in the first half.

Probabilities are `OblivCircuit.uprob`, the uniform measure on a finite type.
-/

namespace OptBins

open Finset

/-- Number of balls of the throw `f` landing in bin `j`. -/
def load {n B : ℕ} (f : Fin n → Fin B) (j : Fin B) : ℕ :=
  (univ.filter fun i => f i = j).card

/-- Correct Cuckoo assignment with stash at most `s`: each ball is placed in one of its two
bin choices or in the stash (`none`); placed balls occupy distinct bins; at most `s` balls
are in the stash. -/
def ValidCuckoo {n m : ℕ} (u v : Fin n → Fin m) (s : ℕ) : Prop :=
  ∃ a : Fin n → Option (Fin m),
    (∀ i, a i = none ∨ a i = some (u i) ∨ a i = some (v i)) ∧
    (∀ i j, a i ≠ none → a i = a j → i = j) ∧
    (univ.filter fun i => a i = none).card ≤ s

/-- Loads of the first `m` of `m + m` bins. -/
def lowLoads {n m : ℕ} (f : Fin n → Fin (m + m)) : Fin m → ℕ :=
  fun j => load f (Fin.castAdd m j)

/-- Loads of the last `m` of `m + m` bins. -/
def highLoads {n m : ℕ} (f : Fin n → Fin (m + m)) : Fin m → ℕ :=
  fun j => load f (Fin.natAdd m j)

/-- Number of balls in the first half of `m + m` bins. -/
def lowCount {n m : ℕ} (f : Fin n → Fin (m + m)) : ℕ :=
  (univ.filter fun i => (f i : ℕ) < m).card

end OptBins


