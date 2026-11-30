-- Prove2me | Definitions.hex_c7.hex_e9.Def_HypergraphUnreliability_FPRAS_DiscreteAlg
-- name    : HypergraphUnreliability_FPRAS_DiscreteAlg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:45:07.68541+00:00
-- url     : https://prove2.me/theorems/c7e9a7b6-a44c-4f51-8bc4-701a0fb76594
-- title:
--   A machine-friendly evaluator of the discrete sampler
-- statement:
--   A machine-friendly evaluator of the discrete protected-pair sampler on plain data (`HypergraphUnreliability_FPRAS_DiscreteData`), designed so that each step is visibly polynomial time.
--
--   **Integer weights.** A chain state is a triple $(f,W,t)$: the list $f$ of representatives and an integer weight $W$ together with a counter $t$, standing for the rational weight $W/2^{Qt}$. A killing event with threshold $k_e$ multiplies $W$ by $k_e$ and increments $t$; a ringing event contracts $f$ (`stepA`, `chainA`). The pair value is
--   $$\frac{W}{2^{Qt}\binom{K}{2}},\qquad K=\#\{\text{distinct entries of } f\}.$$
--
--   **Bit draws.** For a list of coins $c_0c_1\ldots$ (with $c_i=0$ past the end of the list) the draw at position $p$ of width $q$ is the binary number $c_pc_{p+1}\cdots c_{p+q-1}$, most significant bit first (`draw`). The events of a chain are listed by a single index $k<L\cdot 2m$: edge $\lfloor (k \bmod 2m)/2\rfloor$, copy $k \bmod 2$, bits at $\mathrm{off}+kQ$ (`evA`).
--
--   **Clipped parameters.** Given plain data $d$ and a bound $B$, `prm d B` computes the parameters $(n,m,L,Q)$, the edges with their thresholds $k_e$, and $(\mathrm{chainBits},\mathrm{sampleBits},S,\min(S,B),r)$ of the data in which the vertex count is replaced by $\min(n,B)$. A batch averages $\min(S,B)$ samples, or returns the sample at offset $0$ when no bits are used at all; the output is $\min\{1,\text{median of the } r \text{ batch averages}\}$ (`outA`). Finally `core ((d, coins), B)` is the written fraction (numerator, then denominator, in the self-delimiting code `natCode`) of this output.
--
--   When $n\le B$ and $S\le B$ (or no bits are used) the evaluator computes exactly the output of the sampler on plain data, while for every input all its loops are bounded by the input size; this is the deterministic phase of the polynomial-time sampling machine.
--
--   **Formalization Note.** The median is computed with `List.mergeSort`; the vertex count is clipped through `clip d B = (min d.1 B, d.2)`.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §7.4 and §8 (running time of the sampler); an implementation of the definition HypergraphUnreliability_FPRAS_DiscreteData.

import Mathlib
import Definitions.hex_a2.hex_f7.Def_HypergraphUnreliability_FPRAS_DiscreteData
import Definitions.hex_63.hex_0d.Def_HypergraphUnreliability_FPRAS_DiscreteMachine

/-!
A machine-friendly evaluator of the discrete sampler on plain data: weights are kept as integer
pairs `(W, t)` meaning `W / 2^(Q t)`, the bit draws are binary folds over the coin list, and all
loop bounds are clipped by a unary size bound `B`.
-/

namespace HypergraphUnreliability.FPRAS.DData

namespace PT

/-- One event on the integer state `(f, W, t)`: the weight is `W / 2^(Q t)`. -/
def stepA (a b : ℕ) (st : List ℕ × ℕ × ℕ) (ev : Ev) : List ℕ × ℕ × ℕ :=
  if 2 ≤ (endpoints st.1 ev.1).length ∧
      ¬ (a ∈ contract st.1 (endpoints st.1 ev.1) (head (endpoints st.1 ev.1) ev.2.2.1) ∧
        b ∈ contract st.1 (endpoints st.1 ev.1) (head (endpoints st.1 ev.1) ev.2.2.1)) then
    (st.1, st.2.1 * ev.2.1, st.2.2 + 1)
  else if ev.2.1 ≤ ev.2.2.2 then
    (contract st.1 (endpoints st.1 ev.1) (head (endpoints st.1 ev.1) ev.2.2.1), st.2.1, st.2.2)
  else st

/-- The chain fold on the integer state. -/
def chainA (p : ((ℕ × ℕ) × List Ev) × List ℕ) : List ℕ × ℕ × ℕ :=
  p.1.2.foldl (stepA p.1.1.1 p.1.1.2) (p.2, 1, 0)

end PT

namespace Alg

open Parse PT

/-- Parameters `(n, m, L, Q)`, edges with thresholds, `(chainBits, sampleBits, S, S', r)`. -/
abbrev Prm : Type := (ℕ × ℕ × ℕ × ℕ) × List (List ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)

abbrev Ctx : Type := Prm × List Bool

def clip (d : RawData) (B : ℕ) : RawData := (min d.1 B, d.2)

def prmOf (d : RawData) (B : ℕ) : Prm :=
  ((n d, m d, L d, Q d), d.2.1.map (fun ed => (ed.1, keep d ed.2.1 ed.2.2)),
    (chainBits d, sampleBits d, S d, min (S d) B, r d))

def prm (d : RawData) (B : ℕ) : Prm := prmOf (clip d B) B

def draw (coins : List Bool) (pos q : ℕ) : ℕ :=
  (List.range q).foldl (fun v i => 2 * v + (coins.getD (pos + i) false).toNat) 0

def evA (c : Ctx) (off : ℕ) : List Ev :=
  (List.range (c.1.1.2.2.1 * (2 * c.1.1.2.1))).map (fun k =>
    ((c.1.2.1.getD (k % (2 * c.1.1.2.1) / 2) ([], 0)).1,
      (c.1.2.1.getD (k % (2 * c.1.1.2.1) / 2) ([], 0)).2,
      decide (k % 2 = 1), draw c.2 (off + k * c.1.1.2.2.2) c.1.1.2.2.2))

def finish (q : ℕ) (st : List ℕ × ℕ × ℕ) : ℚ :=
  (st.2.1 : ℚ) / 2 ^ (q * st.2.2) / ((st.1.dedup.length.choose 2 : ℕ) : ℚ)

def pairA (c : Ctx) (a b off : ℕ) : ℚ :=
  finish c.1.1.2.2.2 (chainA (((a, b), evA c off), List.range c.1.1.1))

def sampleA (c : Ctx) (off : ℕ) : ℚ :=
  ((List.range c.1.1.1).flatMap (fun a => (List.range c.1.1.1).map (fun b =>
    if a < b then pairA c a b (off + (a * c.1.1.1 + b) * c.1.2.2.1) else 0))).sum

def batchA (c : Ctx) (j : ℕ) : ℚ :=
  if c.1.2.2.2.1 = 0 then sampleA c 0 else
    ((List.range c.1.2.2.2.2.2.1).map (fun i =>
      sampleA c ((j * c.1.2.2.2.2.1 + i) * c.1.2.2.2.1))).sum / (c.1.2.2.2.2.2.1 : ℚ)

def medianA (c : Ctx) : ℚ :=
  (((List.range c.1.2.2.2.2.2.2).map (batchA c)).mergeSort (fun x y => decide (x ≤ y))).getD
    (c.1.2.2.2.2.2.2 / 2) 0

def outA (c : Ctx) : ℚ := min 1 (medianA c)

/-- The deterministic core: the code of the output on the data `d`, coins and size bound `B`. -/
def core (p : (RawData × List Bool) × ℕ) : List Bool :=
  fracCode (Discrete.outFrac (outA (prm p.1.1 p.2, p.1.2)))

end Alg

end HypergraphUnreliability.FPRAS.DData


