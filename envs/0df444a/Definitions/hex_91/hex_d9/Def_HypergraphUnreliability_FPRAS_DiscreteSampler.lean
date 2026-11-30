-- Prove2me | Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler
-- name    : HypergraphUnreliability_FPRAS_DiscreteSampler
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:04.586228+00:00
-- url     : https://prove2.me/theorems/91d9a5c4-4085-46d3-b093-15970b6809cf
-- title:
--   A discrete protected-pair sampler with exact rational weights
-- statement:
--   A fully discrete version of the protected-pair importance sampler of §§3–8, used to prove Theorem 1.1. All its arithmetic is exact, so it needs no horizon approximation, no Euler or fixed-bit error analysis, and no minimum-cut normalization.
--
--   Let $x$ be an input of Theorem 1.1 with $n$ vertices, edge labels $e$ (there are $m$ of them) and written failure probabilities $p_e=A_e/B_e$. Put $\beta=\sum_e(b_e+2)$, where $b_e$ is the binary length of $B_e$, and set
--   $$L=n\beta+n,\qquad 2^Q>64\,L\,m\,\lceil\varepsilon^{-1}\rceil,\qquad k_e=\max\{k\le 2^Q:\ (k/2^Q)^{2L}\le p_e\},\qquad y_e=k_e/2^Q .$$
--
--   **The chain.** For a protected pair $w=\{a,b\}$ the chain starts from the singleton marked state with weight $1$ and runs $L$ steps. In each step the copies $(e,0),(e,1)$ of the edges are visited in the order of the labels; each visit uses $Q$ fresh fair bits read as an integer $J\in[0,2^Q)$. If the copy is killing for $w$ in the current state, it is suppressed and the weight is multiplied by $y_e$. Otherwise the copy rings iff $J\ge k_e$ (probability $1-y_e$), and a ringing copy contracts with the minimum/maximum head rule of §3. The pair value is the final weight divided by $\binom{K}{2}$, where $K$ is the final number of blocks.
--
--   **The estimator.** One sample is the sum of the pair values over all pairs $a<b$, each on its own block of bits. A batch averages $S=512\binom n2\lceil\varepsilon^{-1}\rceil^2+1$ samples; the output is
--   $$\hat u=\min\{1,\ \text{median of } r=2b_\delta+1 \text{ batch averages}\},$$
--   where $b_\delta$ is the binary length of the denominator of $\delta$. All bits are fixed in advance: $r\,S\,n^2\cdot 2mL\,Q$ of them.
--
--   **Comparison measure.** Neither copy of $e$ rings in any step with probability $p'_e=y_e^{2L}$, and the definition records $u'=u_H(p')$.
--
--   **Role.** The estimator is unbiased for $u'$, and Lemma 4.1 bounds every sample pointwise by $2\binom n2u'$. Lemma 9.1 relates $u'$ to $u_H(p)$, and a median of batch means gives the relative guarantee.
--
--   **Formalization Note.** Bits are read from a stream $\omega:\mathbb N\to\{0,1\}$, pair $(a,b)$ of a sample at offset $\mathrm{off}$ using the block at $\mathrm{off}+(an+b)\cdot\mathrm{chainBits}$, and event $(s,e,c)$ using the $Q$ bits at index $s\cdot 2m+2e+c$ of that block.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §§3–8 (Definition 3.1, Definition 4.2, (5.2), §7.4, §8) and §9.1; a discretization of that construction.

import Mathlib
import Definitions.hex_4f.hex_26.Def_HypergraphUnreliability_FPRAS_Instance
import Definitions.hex_c4.hex_f7.Def_HypergraphUnreliability_FPRAS_Contraction
import Definitions.hex_72.hex_34.Def_HypergraphUnreliability_FPRAS_EulerSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

namespace Discrete

open LabeledHypergraph

variable (x : RawInstance)

/-- The number `m` of edge labels of the input. -/
def m : ℕ := x.edges.length

/-- The written numerator and denominator of `p_e`. -/
def numOf (e : Fin x.edges.length) : ℕ := (x.edges.get e).fail.num
def denOf (e : Fin x.edges.length) : ℕ := (x.edges.get e).fail.den

/-- `β = ∑_e (b_e + 2)`, `b_e` the binary length of the written denominator of `p_e`. -/
def β : ℕ := ∑ e : Fin x.edges.length, (Nat.size (denOf x e) + 2)

/-- The number of discrete steps `L = n β + n`. -/
def L : ℕ := x.n * β x + x.n

/-- `⌈ε⁻¹⌉ = ⌈B/A⌉` for `ε = A/B`. -/
def cε : ℕ := (x.ε.den + x.ε.num - 1) / x.ε.num

/-- The bit width `Q` of one draw: `2^Q > 64 L m ⌈ε⁻¹⌉`. -/
def Q : ℕ := Nat.size (64 * L x * m x * cε x)

/-- `k_e`: the largest `k ≤ 2^Q` with `(k / 2^Q)^{2L} ≤ p_e`, i.e. `k^{2L} B_e ≤ A_e 2^{2LQ}`. -/
def keep (e : Fin x.edges.length) : ℕ :=
  Nat.findGreatest (fun k => k ^ (2 * L x) * denOf x e ≤ numOf x e * 2 ^ (2 * L x * Q x)) (2 ^ Q x)

/-- The per-copy, per-step survival probability `y_e = k_e / 2^Q` of a copy of `e`. -/
def y (e : Fin x.edges.length) : ℚ := (keep x e : ℚ) / 2 ^ Q x

/-- The comparison failure probabilities `p′_e = y_e^{2L}`: the probability that neither copy of
`e` rings in any of the `L` steps. -/
def compProb (e : Fin x.edges.length) : ℝ := ((y x e : ℚ) : ℝ) ^ (2 * L x)

/-- `u′ = u_H(p′)`. -/
def compTarget : ℝ := x.hypergraph.unreliability (compProb x)

/-- The number of `Q`-bit draws of one protected chain: `L` steps, each over the `2m` copies. -/
def events : ℕ := L x * (2 * m x)

/-- Bits of one protected chain. -/
def chainBits : ℕ := events x * Q x

/-- Bits of one sample: one block of `chainBits` for every ordered pair `(a, b)` of vertices; only
the blocks with `a < b` are read. -/
def sampleBits : ℕ := x.n * x.n * chainBits x

/-- `N = binom(n, 2)`. -/
def N : ℕ := x.n.choose 2

/-- Samples per batch. -/
def S : ℕ := 512 * N x * cε x ^ 2 + 1

/-- Number of batches, odd, with `2^{-r} ≤ δ`. -/
def r : ℕ := 2 * Nat.size x.δ.den + 1

/-- All bits used. -/
def totalBits : ℕ := r x * S x * sampleBits x

/-- One event of the protected chain for the pair `w`, on the copy `(e, c)` with the drawn value
`J ∈ [0, 2^Q)`: a killing copy is suppressed and multiplies the likelihood weight by `y_e`; any
other copy rings iff `J ≥ k_e`, and a ringing copy contracts (a loop contracts to itself). -/
def stepState (w : VertexPair x.n) (st : MarkedState x.n × ℚ) (e : Fin x.edges.length) (c : Bool)
    (J : ℕ) : MarkedState x.n × ℚ :=
  if x.hypergraph.IsKilling w st.1 e c then (st.1, st.2 * y x e)
  else if keep x e ≤ J then (x.hypergraph.contract st.1 e c, st.2) else st

/-- The `Q`-bit value of the draw of event `i` of a chain whose bits start at `off`. -/
def draw (ω : ℕ → Bool) (off i : ℕ) : ℕ := bitsValue ω (off + i * Q x) (Q x)

/-- Step `s` of the protected chain: the copies `(e, 0), (e, 1)` for `e = 0, …, m - 1`, in order;
the event index of `(s, e, c)` is `s · 2m + 2e + c`. -/
def round (w : VertexPair x.n) (ω : ℕ → Bool) (off s : ℕ) (st : MarkedState x.n × ℚ) :
    MarkedState x.n × ℚ :=
  (List.finRange x.edges.length).foldl (fun st e =>
    ([false, true] : List Bool).foldl (fun st c =>
      stepState x w st e c (draw x ω off (s * (2 * m x) + 2 * e.val + c.toNat))) st) st

/-- The protected chain: `L` steps from the singleton state with weight `1`. -/
def runChain (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) : MarkedState x.n × ℚ :=
  (List.range (L x)).foldl (fun st s => round x w ω off s st) (MarkedState.init, 1)

/-- The value contributed by the protected pair `w`: the likelihood weight divided by the number
`binom(K, 2)` of surviving representative pairs. -/
def pairValue (w : VertexPair x.n) (ω : ℕ → Bool) (off : ℕ) : ℚ :=
  let st := runChain x w ω off
  st.2 / ((MarkedState.K st.1).choose 2 : ℕ)

/-- One sample: the sum over all pairs `a < b` of the pair values, pair `(a, b)` reading the
block of bits at `off + (a n + b) · chainBits`. -/
def sampleValue (ω : ℕ → Bool) (off : ℕ) : ℚ :=
  ∑ a : Fin x.n, ∑ b : Fin x.n,
    if h : a < b then
      pairValue x ⟨{a, b}, Finset.card_pair (ne_of_lt h)⟩ ω (off + (a.val * x.n + b.val) * chainBits x)
    else 0

/-- The average of the `j`-th batch of `S` samples. -/
def batchAverage (ω : ℕ → Bool) (j : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (S x), sampleValue x ω ((j * S x + i) * sampleBits x)) / S x

/-- The median of the `r` batch averages. -/
def median (ω : ℕ → Bool) : ℚ :=
  (((List.range (r x)).map (batchAverage x ω)).insertionSort (· ≤ ·)).getD (r x / 2) 0

/-- The output `min{1, median}`. -/
def output (ω : ℕ → Bool) : ℚ := min 1 (median x ω)

end Discrete

end HypergraphUnreliability.FPRAS


