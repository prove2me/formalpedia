-- Prove2me | Definitions.hex_50.hex_ef.Def_LogUtilityMarketMaker_BinarySearch
-- name    : LogUtilityMarketMaker_BinarySearch
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:01.990506+00:00
-- url     : https://prove2.me/theorems/50efbb1d-1818-55e2-be43-1c803394978d
-- title:
--   Algorithm 2 (binary search for $C(q)$), Algorithm 3 (sampling estimate of $U_2$), the sample space and its uniform probability
-- statement:
--   **Algorithm 2.** Given $C_0>0$, $\varepsilon>0$, $q_{\max}$ and an estimate $\hat U$ of $U$ for each round, start with the bracket $[a^1,b^1]=[\max\{q_{\max},C_0\},\,C_0+q_{\max}]$. While $b^t/a^t>e^\varepsilon$: put $\hat C^t=(a^t+b^t)/2$; if $\hat U^t>\log C_0+\varepsilon$ the next bracket is $[a^t,\hat C^t]$; else if $\hat U^t\le\log C_0-\varepsilon$ it is $[\hat C^t,b^t]$; otherwise the loop breaks. The output is $\hat C^t$ after a break, and the midpoint $(a+b)/2$ of the final bracket when the while condition fails. Rounds are numbered from $0$ in Lean (round $k$ is the paper's $t=k+1$); `alg2State … k` is the state before round $k$, either `active a b` (bracket $[a,b]$) or `broke c`; `RoundExecuted … k` says round $k$ runs. The estimate of round $k$ at candidate $c$ is `uhat k c`. The output is read off the state after $T=\lceil\log_2(1/\varepsilon)\rceil$ rounds (natural-number ceiling, $T=0$ for $\varepsilon\ge1$), when the loop has exited (Lemma 3.2).
--
--   **Algorithm 3 and the probability space.** For an integral state $q:\{0,\dots,N-1\}\to\mathbb N$, let $S=\{j:q_j<q_{\max}\}$, $L=\max\{0,\log(C_0+q_{\max})\}$ and $m=\lceil T L^2\log(2/\delta)/(2\varepsilon^2)\rceil$. In each of the $T$ rounds, $m$ indices $i_1,\dots,i_m$ are drawn i.i.d. uniformly from $S$ (none if $S=\emptyset$), independently across rounds, and
--   $$\hat U_2^t=\frac{N-s_{q_{\max}}}{N}\cdot\frac1m\sum_{r=1}^m\log(\hat C^t-q_{i_r}),$$
--   with $\hat U_2^t=0$ when no index is drawn. The estimate used by Algorithm 2 is $\hat U^t=U_1(\hat C^t)+\hat U_2^t$. The sample space is the finite set of arrays (round, draw) $\mapsto$ index in $S$, with the uniform distribution (the product of the uniform laws of the draws); `sampleProb E` is the fraction of arrays in the event $E$. `randomOutput ω` is Algorithm 2's output on the samples $\omega$.
--
--   **Formalization Note.** The printed line 19, "Return $\hat C^t$", follows "$t=t+1$" and names a midpoint that was never computed; the output is the proof's $\hat C^T=(a^T+b^T)/2$ on a normal exit and the current $\hat C^t$ on a break. The printed "sample $X_i$ as long as $X_i\neq\log(\hat C-q_{\max})$" is rejection sampling, i.e. uniform sampling from $S$. $m$ is rounded up. $\hat U_2=0$ is an explicit convention when nothing is drawn ($S=\emptyset$, where $U_2\equiv0$; or $m=0$, which with $S\ne\emptyset$ and $T\ge1$ happens only for $\delta\ge2$). Rounds $k\ge T$ have no samples and get $\hat U_2=0$; by Lemma 3.2 they never run.
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, §3, Algorithms 2 and 3 (PDF p. 5)

import Mathlib
import Definitions.hex_7b.hex_48.Def_LogUtilityMarketMaker_CLUM

namespace LogUtilityMarketMaker

open Finset

/-! # Algorithms 2 and 3: binary search for `C(q)` with sampled estimates

arXiv:2510.12952v1, §3 (PDF p. 5), Algorithms 2 and 3.

**Algorithm 2** keeps a bracket `[a, b]`, starting from `a¹ = max{q_max, C₀}`, `b¹ = C₀ + q_max`.
While `b/a > e^ε` it takes `Ĉ = (a + b)/2`, obtains an estimate `Û` of `U(Ĉ)`, and moves to
`[a, Ĉ]` if `Û > log C₀ + ε`, to `[Ĉ, b]` if `Û ≤ log C₀ − ε`, and breaks otherwise.

Rounds are numbered from `0` here: round `k` is the paper's round `t = k + 1`, and
`alg2State … k` holds the paper's bracket `[a^{k+1}, b^{k+1}]` while the loop is active.
The estimate of round `k` at candidate `c` is `uhat k c` (the paper's `Û^{k+1}` at `Ĉ^{k+1} = c`);
the deterministic part of the analysis (Lemma 3.2) quantifies over every estimate function.

**Algorithm 3** draws `m` outcome indices i.i.d. uniformly from `{j : q_j < q_max}` (the printed
"sample `X_i` as long as `X_i ≠ log(Ĉ − q_max)`" is rejection sampling from the uniform law on the
outcomes) and returns `Û₂ = ((N − s_qmax)/N) · (1/m) · Σ_r log(Ĉ − q_{i_r})`. -/

/-- The state of Algorithm 2 before a test of the while condition: `active a b` — the current
bracket is `[a, b]` (the loop continues iff `b/a > e^ε`, and the state is left unchanged once
that test fails); `broke c` — the loop exited through the `Break` of line 17 at candidate `c`. -/
inductive Alg2State
  | active (a b : ℝ)
  | broke (c : ℝ)

/-- One pass of the while loop of Algorithm 2 (lines 5–18), round `k`, estimate function `uhat`. -/
noncomputable def alg2Step (C0 ε : ℝ) (uhat : ℕ → ℝ → ℝ) (k : ℕ) : Alg2State → Alg2State
  | .active a b =>
      if Real.exp ε < b / a then
        if Real.log C0 + ε < uhat k ((a + b) / 2) then .active a ((a + b) / 2)
        else if uhat k ((a + b) / 2) ≤ Real.log C0 - ε then .active ((a + b) / 2) b
        else .broke ((a + b) / 2)
      else .active a b
  | .broke c => .broke c

/-- The state of Algorithm 2 before round `k` (`k = 0`: lines 3–4, `a¹ = max{q_max, C₀}`,
`b¹ = C₀ + q_max`). -/
noncomputable def alg2State (C0 ε qmax : ℝ) (uhat : ℕ → ℝ → ℝ) : ℕ → Alg2State
  | 0 => .active (max qmax C0) (C0 + qmax)
  | k + 1 => alg2Step C0 ε uhat k (alg2State C0 ε qmax uhat k)

/-- Round `k` of the while loop is executed: the loop is still active with bracket `[a, b]` and
the while condition `b/a > e^ε` holds. -/
def RoundExecuted (C0 ε qmax : ℝ) (uhat : ℕ → ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ a b : ℝ, alg2State C0 ε qmax uhat k = .active a b ∧ Real.exp ε < b / a

/-- `T = ⌈log₂(1/ε)⌉`, read with the natural-number ceiling (`T = 0` for `ε ≥ 1`). -/
noncomputable def roundsT (ε : ℝ) : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊

/-- The value returned by Algorithm 2 from a halted state: on a normal exit (while condition
false) the midpoint `(a + b)/2` of the final bracket, i.e. the proof's `Ĉ^T = (a^T + b^T)/2`;
after a `Break`, the current candidate `Ĉ^t`. -/
noncomputable def Alg2State.output : Alg2State → ℝ
  | .active a b => (a + b) / 2
  | .broke c => c

/-- The output of Algorithm 2: the value of the state after `T` rounds. By Lemma 3.2 the loop has
exited by then whatever the estimates are, so this is the algorithm's return value. -/
noncomputable def alg2Output (C0 ε qmax : ℝ) (uhat : ℕ → ℝ → ℝ) : ℝ :=
  (alg2State C0 ε qmax uhat (roundsT ε)).output

/-! ## Algorithm 3 and the probability space (integral quantities, §3 standing assumption) -/

variable {N : ℕ}

/-- The state as a real vector. -/
noncomputable def realState (q : Fin N → ℕ) : Fin N → ℝ := fun j => (q j : ℝ)

/-- `q_max` of an integral state, as a natural number. -/
def natQmax (q : Fin N → ℕ) : ℕ := univ.sup q

/-- The outcomes sampled by Algorithm 3: `{j : q_j < q_max}`. -/
abbrev Below (q : Fin N → ℕ) := {j : Fin N // q j < natQmax q}

/-- `L = max{0, log(C₀ + q_max)}` (Algorithm 3, line 3). -/
noncomputable def rangeL (C0 : ℝ) (q : Fin N → ℕ) : ℝ :=
  max 0 (Real.log (C0 + (natQmax q : ℝ)))

/-- `m = T · L² · log(2/δ) / (2ε²)` (Algorithm 3, line 5), rounded up: `⌈m⌉` samples are drawn. -/
noncomputable def sampleSize (C0 ε δ : ℝ) (q : Fin N → ℕ) : ℕ :=
  ⌈(roundsT ε : ℝ) * rangeL C0 q ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2)⌉₊

/-- The number of draws made per round: `⌈m⌉`, and none when `{j : q_j < q_max}` is empty
(then `s_qmax = N` and `U₂ ≡ 0` is the empty sum). -/
noncomputable def drawCount (C0 ε δ : ℝ) (q : Fin N → ℕ) : ℕ :=
  if Fintype.card (Below q) = 0 then 0 else sampleSize C0 ε δ q

/-- The sample space: for each of the `T` rounds, the `drawCount` indices drawn in that round. -/
abbrev SampleArray (C0 ε δ : ℝ) (q : Fin N → ℕ) :=
  Fin (roundsT ε) → Fin (drawCount C0 ε δ q) → Below q

/-- Algorithm 3's estimate from `d` drawn indices `x` at candidate `c`:
`Û₂ = ((N − s_qmax)/N) · (1/d) · Σ_r log(c − q_{x_r})`. With no draws (`d = 0`: nothing to sample,
or `⌈m⌉ = 0`, which happens only for `δ ≥ 2`) the estimate is `0` by explicit convention. -/
noncomputable def estimateU2 (q : Fin N → ℕ) (d : ℕ) (x : Fin d → Below q) (c : ℝ) : ℝ :=
  if d = 0 then 0
  else (((N : ℝ) - (sqmax (realState q) : ℝ)) / (N : ℝ)) *
    ((1 / (d : ℝ)) * ∑ r, Real.log (c - (q (x r).1 : ℝ)))

/-- `Û₂` of round `k` at candidate `c`, computed from block `k` of the sample array (rounds use
independent samples). Rounds `k ≥ T` are never executed (Lemma 3.2); they get `0`. -/
noncomputable def sampledU2 (C0 ε δ : ℝ) (q : Fin N → ℕ) (ω : SampleArray C0 ε δ q) (k : ℕ)
    (c : ℝ) : ℝ :=
  if h : k < roundsT ε then estimateU2 q (drawCount C0 ε δ q) (ω ⟨k, h⟩) c else 0

/-- `Û = U₁(Ĉ) + Û₂` (Algorithm 2, lines 7–9); `U₁` is computed exactly from the ORACLE values
`q_max`, `s_qmax`. -/
noncomputable def sampledEstimate (C0 ε δ : ℝ) (q : Fin N → ℕ) (ω : SampleArray C0 ε δ q)
    (k : ℕ) (c : ℝ) : ℝ :=
  U1 (realState q) c + sampledU2 C0 ε δ q ω k c

/-- The output of Algorithm 2 run on the samples `ω`. -/
noncomputable def randomOutput (C0 ε δ : ℝ) (q : Fin N → ℕ) (ω : SampleArray C0 ε δ q) : ℝ :=
  alg2Output C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω)

open Classical in
/-- The probability of an event over the samples: the uniform distribution on the finite sample
array, which is the product of the uniform laws of the individual i.i.d. draws. The sample array
is never empty (no draws are made when `{j : q_j < q_max}` is empty). -/
noncomputable def sampleProb (C0 ε δ : ℝ) (q : Fin N → ℕ) (E : SampleArray C0 ε δ q → Prop) :
    ℝ :=
  ((univ.filter E).card : ℝ) / (Fintype.card (SampleArray C0 ε δ q) : ℝ)

end LogUtilityMarketMaker


