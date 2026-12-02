-- Prove2me | Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
-- name    : PowerOfDUniversality_Diffusion_Schemes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T08:20:26.676827+00:00
-- url     : https://prove2.me/theorems/3d50fcae-7b68-57b0-a4ad-209167d5452f
-- title:
--   §3.2–3.3, pp. 12–15 — S-coupled dispatch schemes JSQ, MJSQ(n), JSQ(n,d) on the primitives of a JSQ(d) system; closeness in probability
-- statement:
--   Fix a system with $N$ servers and buffer $b$, given by its primitives: an initial occupancy vector $Q(0)$, the interarrival times $E_1,E_2,\dots$ of the uniformizing Poisson clock, and the marks $M_1,M_2,\dots$ of the clock events (an arrival with its sampled set of $d$ ordered positions, or a departure at an ordered position). This file runs **other dispatch schemes on the same primitives**. Using the same clock and the same marks for several schemes is the paper's **S-coupling** (p. 12): arrival epochs, and the departure clock of the $k$-th ordered server, are shared by all systems.
--
--   1. A *mark-based dispatch rule* is a map $\mathrm{pos}$ from marks to ordered positions. Under it, an arrival with mark $m$ joins the ordered server at position $\mathrm{pos}(m)$ and updates the occupancy vector by (3.3); a departure at position $k$ updates it by (3.2). The state after $n$ events, the occupancy process $Q^{\mathrm{pos}}(t)$ (the state after the $\Pi(t)$ clock events in $[0,t]$), and its diffusion scaling
--   $$\bar Q^{\mathrm{pos}}_1(t)=-\frac{N-Q^{\mathrm{pos}}_1(t)}{\sqrt N},\qquad \bar Q^{\mathrm{pos}}_i(t)=\frac{Q^{\mathrm{pos}}_i(t)}{\sqrt N}\ (i\ge2)$$
--   are defined exactly as for JSQ$(d)$.
--   2. **JSQ** always uses position $1$; **MJSQ$(n)$** always uses position $n+1$ (p. 12).
--   3. **JSQ$(n,d)$** (p. 15) takes the JSQ$(d)$ choice $c$ (the lowest sampled position) when $c\le n+1$, and otherwise sends the task to one of the $n+1$ lowest ordered servers, here position $n+1$. It belongs to the class CJSQ$(n)$, and it differs in decision from JSQ$(d)$ only when $c>n+1$.
--   4. The auxiliary sequence of the proof of Proposition 5.1 (p. 32) is $n(N)=\lceil N\log N/d(N)\rceil$.
--   5. Two sequences of $\ell_1$-valued processes $X^N,Y^N$ on common probability spaces are **close in probability, uniformly on compacts**, if for every $t\ge0$ and $\varepsilon>0$
--   $$\mathbb P\Big(\sup_{s\in[0,t]}\|X^N(s)-Y^N(s)\|_1\ge\varepsilon\Big)\longrightarrow0\qquad(N\to\infty).$$
--
--   These are the objects compared in Claims (i)–(iii) of the proof of Proposition 5.1: JSQ$(d(N))$, JSQ$(n(N),d(N))$, MJSQ$(n(N))$ and JSQ, all S-coupled.
--
--   **Formalization Note** The paper's JSQ$(n,d)$ picks the fallback server uniformly at random among the $n+1$ lowest; here the fallback is the deterministic position $n+1$, which keeps the scheme in CJSQ$(n)$ (the only property the proof uses) and makes it a function of the mark alone. $n(N)$ is computed with Lean's conventions ($\lceil\cdot\rceil$ of a real into $\mathbb N$, division by $0$ is $0$).
-- source:
--   Mukherjee, Borst, van Leeuwaarden & Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §3.2 (p. 12: S-coupling, MJSQ(n), CJSQ(n)), §3.3 (p. 15: JSQ(n,d)), proof of Proposition 5.1 (p. 32: n(N) = N log N / d(N))

import Mathlib
import Definitions.hex_22.hex_45.Def_PowerOfDUniversality_Diffusion_System
import Definitions.hex_f2.hex_c7.Def_PowerOfDUniversality_Diffusion_PathSpace

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion

/-!
Mukherjee, Borst, van Leeuwaarden & Whiting, arXiv:1612.00723v2, §3.2–3.3 (pp. 12–15) and the
proof of Proposition 5.1 (p. 32): dispatch schemes other than JSQ(d) run on the **same**
primitives `(Q₀, E, M)` as a given JSQ(d) system. Running several schemes on the same clock and
the same marks is the paper's **S-coupling** (p. 12): arrival epochs and the departure clocks of
the `k`-th ordered server are synchronized across the systems.

A *mark-based dispatch rule* `pos : Mark → ℕ` sends an arrival with mark `m` to the ordered
position `pos m`; departures are as in the JSQ(d) system. JSQ(d) itself is the rule
`jsqdPosition`.
-/

/-- One event of the uniformized chain under the dispatch rule `pos`: an arrival with mark `m`
is routed to ordered position `pos m` and updates the state by (3.3); a departure at position
`k` updates it by (3.2). -/
noncomputable def stepRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q : ℕ → ℕ) (m : Mark) : ℕ → ℕ :=
  if m.arrival then arrive b N Q (pos m) else depart N Q m.pos

/-- The state after the first `n` events under the rule `pos`, from `Q₀`; event number `n ≥ 1`
uses the mark `M n`. -/
noncomputable def stateAfterRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (M : ℕ → Mark) : ℕ → ℕ → ℕ
  | 0 => Q₀
  | n + 1 => stepRule b N pos (stateAfterRule b N pos Q₀ M n) (M (n + 1))

/-- The occupancy process under the rule `pos`, S-coupled with the JSQ(d) system with
primitives `(Q₀, E, M)`: the state after the `Π(t)` events of the common clock in `[0, t]`. -/
noncomputable def occupancyProcessRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (E : ℕ → ℝ) (M : ℕ → Mark) (t : ℝ) : ℕ → ℕ :=
  stateAfterRule b N pos Q₀ M (BellWilliams2001.ThresholdPolicy.renewalCount
    (BellWilliams2001.ThresholdPolicy.partialSum E) t).toNat

/-- The diffusion-scaled occupancy process (p. 7) under the rule `pos`, as an `ℓ¹`-valued path. -/
noncomputable def diffusionProcessRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ)
    (E : ℕ → ℝ) (M : ℕ → Mark) (t : ℝ) : ℕ → ℝ :=
  diffScaled N (occupancyProcessRule b N pos Q₀ E M t)

/-- The ordinary **JSQ** policy: every arrival joins ordered position `1` (a shortest queue). -/
def jsqPosition : Mark → ℕ := fun _ => 1

/-- **MJSQ(n)** (p. 12): every arrival joins precisely the `(n + 1)`-th ordered server. -/
def mjsqPosition (n : ℕ) : Mark → ℕ := fun _ => n + 1

/-- **JSQ(n, d)** (p. 15), S-coupled with JSQ(d): the arrival takes the JSQ(d) choice (the lowest
sampled ordered position) if it is one of the `n + 1` lowest ordered positions; otherwise it is sent
to one of the `n + 1` lowest ordered servers, here the `(n + 1)`-th. The scheme belongs to the class
CJSQ(n) and differs in decision from JSQ(d) only when the JSQ(d) choice exceeds `n + 1`. -/
noncomputable def jsqndPosition (n : ℕ) (m : Mark) : ℕ :=
  if jsqdPosition m ≤ n + 1 then jsqdPosition m else n + 1

/-- The auxiliary sequence of the proof of Proposition 5.1 (p. 32), `n(N) = N log N / d(N)`,
rounded up to a natural number. -/
noncomputable def nChoice (d : ℕ → ℕ) (N : ℕ) : ℕ :=
  ⌈(N : ℝ) * Real.log N / d N⌉₊

/-- Two sequences of `ℓ¹`-valued processes `X N`, `Y N` on common probability spaces
`(Ω N, P N)` are **asymptotically indistinguishable in probability, uniformly on compacts**: for
every horizon `t ≥ 0` and every `ε > 0`, `P N (sup_{s ∈ [0, t]} ‖X N (s) − Y N (s)‖₁ ≥ ε) → 0`.
The paper phrases this as the two schemes "differ negligibly" on the diffusion scale. -/
def CloseInProb {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (X Y : ∀ N, Ω N → ℝ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N => P N {ω | ENNReal.ofReal ε ≤
      PowerOfDUniversality.Fluid.supDistL1 (X N ω) (Y N ω) t}) atTop (𝓝 0)

end PowerOfDUniversality.Diffusion


