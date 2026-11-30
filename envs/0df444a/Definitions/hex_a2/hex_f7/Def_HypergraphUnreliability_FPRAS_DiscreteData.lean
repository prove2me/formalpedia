-- Prove2me | Definitions.hex_a2.hex_f7.Def_HypergraphUnreliability_FPRAS_DiscreteData
-- name    : HypergraphUnreliability_FPRAS_DiscreteData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:24:50.25529+00:00
-- url     : https://prove2.me/theorems/a2f7faa6-d5b6-4432-bd06-6db12edf1ed3
-- title:
--   The discrete protected-pair sampler on plain data
-- statement:
--   The discrete protected-pair sampler of `HypergraphUnreliability_FPRAS_DiscreteSampler`, rewritten on plain data so that every step is an elementary list operation.
--
--   An input is represented by its plain data $d=(n,E,(\varepsilon_1,\varepsilon_2),(\delta_1,\delta_2))$: the number $n$ of vertices, the list $E$ of edges (each an incidence list of vertices together with the numerator $A_e$ and denominator $B_e$ of its failure probability $p_e=A_e/B_e$), and the numerators and denominators of $\varepsilon$ and $\delta$. From $d$ the definition computes the parameters of the sampler,
--   $$\beta=\sum_e(b_e+2),\quad L=n\beta+n,\quad c_\varepsilon=\lceil\varepsilon_2/\varepsilon_1\rceil,\quad Q=\operatorname{bitlen}(64\,L\,m\,c_\varepsilon),\quad k_e=\max\{k\le 2^Q:\ k^{2L}B_e\le A_e\,2^{2LQ}\},$$
--   the batch size $S=512\binom n2c_\varepsilon^2+1$ and the number of batches $r=2\operatorname{bitlen}(\delta_2)+1$.
--
--   A marked state is a list $f$ of representatives ($f_v$ is the block of vertex $v$). The current endpoints of an edge are the representatives of its vertices without repetition; the head of copy $c$ is the largest endpoint for $c=1$ and the smallest for $c=0$; contracting replaces every endpoint by the head. One event $(V_e,k_e,c,J)$ of the chain for the pair $\{a,b\}$ acts on a state $(f,W)$ as follows: if the copy has at least two endpoints and contracting it would merge $a$ and $b$ (it is killing), the weight is multiplied by $k_e/2^Q$; otherwise the copy contracts iff $k_e\le J$. The events of a chain are the copies $(e,c)$ of all edges in $L$ rounds, each with $Q$ fresh bits read as the integer $J$. The pair value is the final weight divided by $\binom K2$, $K$ the number of distinct final representatives; a sample sums the pair values over $a<b$; a batch averages $S$ samples; the output is $\min\{1,\text{median of the } r \text{ batch averages}\}$.
--
--   These list forms compute exactly the sampler on `RawInstance`, and they are the starting point for a polynomial-time Turing-machine implementation of its deterministic phase.
--
--   **Formalization Note.** The bit stream is $\omega:\mathbb N\to\mathrm{Bool}$; the chain for $(a,b)$ of the sample at offset $\mathrm{off}$ reads the block at $\mathrm{off}+(an+b)\cdot\mathrm{chainBits}$, and event $(s,e,c)$ reads the $Q$ bits (most significant first) at index $s\cdot 2m+2e+c$ of that block. The median is taken after `List.insertionSort`.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §§3–8 (Definition 3.1, Definition 4.2, (5.2), §7.4, §8); list form of the definition HypergraphUnreliability_FPRAS_DiscreteSampler.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
import Definitions.hex_72.hex_34.Def_HypergraphUnreliability_FPRAS_EulerSampler

/-!
The discrete protected-pair sampler written on plain data (`Parse.RawData`): marked states are
lists of representatives, endpoint sets are deduplicated lists, and all loops are list folds.
-/

namespace HypergraphUnreliability.FPRAS

namespace DData

open Parse

/-- One event of a protected chain: the incidence list of the edge, its threshold `k_e`, the copy
label and the drawn value `J`. -/
abbrev Ev : Type := List ℕ × ℕ × Bool × ℕ

section
variable (d : RawData)

def n : ℕ := d.1
def m : ℕ := d.2.1.length
def β : ℕ := (d.2.1.map (fun e => Nat.size e.2.2 + 2)).sum
def L : ℕ := n d * β d + n d
def cε : ℕ := (d.2.2.1.2 + d.2.2.1.1 - 1) / d.2.2.1.1
def Q : ℕ := Nat.size (64 * L d * m d * cε d)

/-- `k_e` for `p_e = A / B`. -/
def keep (A B : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k ^ (2 * L d) * B ≤ A * 2 ^ (2 * L d * Q d)) (2 ^ Q d)

def events : ℕ := L d * (2 * m d)
def chainBits : ℕ := events d * Q d
def sampleBits : ℕ := n d * n d * chainBits d
def N : ℕ := (n d).choose 2
def S : ℕ := 512 * N d * cε d ^ 2 + 1
def r : ℕ := 2 * Nat.size d.2.2.2.2 + 1

/-- The events of the protected chain whose bits start at `off`, in order. -/
def evList (ω : ℕ → Bool) (off : ℕ) : List Ev :=
  (List.range (L d)).flatMap (fun s =>
    (List.range (m d)).flatMap (fun e =>
      ([false, true] : List Bool).map (fun c =>
        let ed := d.2.1.getD e ([], (0, 0))
        (ed.1, keep d ed.2.1 ed.2.2, c,
          bitsValue ω (off + (s * (2 * m d) + 2 * e + c.toNat) * Q d) (Q d)))))
end

/-- The current endpoints of an edge: the representatives of its vertices, without repetition. -/
def endpoints (f : List ℕ) (vs : List ℕ) : List ℕ := (vs.map (fun v => f.getD v 0)).dedup

/-- The head of copy `c`: the largest endpoint for `c = true`, the smallest for `c = false`. -/
def head (ep : List ℕ) (c : Bool) : ℕ :=
  if c then ep.foldl max (ep.headD 0) else ep.foldl min (ep.headD 0)

/-- The contraction by a copy with endpoints `ep` and head `h`. -/
def contract (f : List ℕ) (ep : List ℕ) (h : ℕ) : List ℕ :=
  f.map (fun v => if v ∈ ep then h else v)

/-- One event of the protected chain for the pair `{a, b}`. -/
def step (Q a b : ℕ) (st : List ℕ × ℚ) (ev : Ev) : List ℕ × ℚ :=
  let ep := endpoints st.1 ev.1
  let f' := contract st.1 ep (head ep ev.2.2.1)
  if 2 ≤ ep.length ∧ ¬ (a ∈ f' ∧ b ∈ f') then (st.1, st.2 * ((ev.2.1 : ℚ) / 2 ^ Q))
  else if ev.2.1 ≤ ev.2.2.2 then (f', st.2) else st

section
variable (d : RawData)

def runChain (a b : ℕ) (ω : ℕ → Bool) (off : ℕ) : List ℕ × ℚ :=
  (evList d ω off).foldl (step (Q d) a b) (List.range (n d), 1)

def pairValue (a b : ℕ) (ω : ℕ → Bool) (off : ℕ) : ℚ :=
  (runChain d a b ω off).2 / (((runChain d a b ω off).1.dedup.length).choose 2 : ℕ)

def sampleValue (ω : ℕ → Bool) (off : ℕ) : ℚ :=
  ((List.range (n d)).flatMap (fun a => (List.range (n d)).map (fun b =>
    if a < b then pairValue d a b ω (off + (a * n d + b) * chainBits d) else 0))).sum

def batchAverage (ω : ℕ → Bool) (j : ℕ) : ℚ :=
  ((List.range (S d)).map (fun i => sampleValue d ω ((j * S d + i) * sampleBits d))).sum / S d

def median (ω : ℕ → Bool) : ℚ :=
  (((List.range (r d)).map (batchAverage d ω)).insertionSort (· ≤ ·)).getD (r d / 2) 0

def output (ω : ℕ → Bool) : ℚ := min 1 (median d ω)
end

end DData

end HypergraphUnreliability.FPRAS


