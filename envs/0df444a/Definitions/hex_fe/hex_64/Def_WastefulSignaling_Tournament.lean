-- Prove2me | Definitions.hex_fe.hex_64.Def_WastefulSignaling_Tournament
-- name    : WastefulSignaling_Tournament
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:38.215576+00:00
-- url     : https://prove2.me/theorems/fe6471b3-34dc-5a73-82b0-a8ce26d29f68
-- title:
--   Signaling tournaments: type CDFs, winning probabilities P_{J,m}, agents
-- statement:
--   Types of agents are independent with CDFs $F_i$ on $[0,1]$ having densities $f_i$, continuous and positive on $(0,1]$. For an opponent set $J$ and $m$ prizes, $P_{J,m}(\theta)=\sum_{T\subseteq J,|T|<m}\prod_{j\in T}(1-F_j(\theta))\prod_{j\in J\setminus T}F_j(\theta)$ is the probability that at most $m-1$ opponents exceed $\theta$ ($P_{J,0}=0$). In the tournament with agents $1,\dots,N$, agent $i$'s benefit is $V_i=s_iP_{\{1..N\}\setminus\{i\},m}$, and her waste ratio is that of the induced single-agent game $(V_i, C_i)$ on $[0,1]$. `IsTournamentAgent` bundles $s_i>0$, the CDF conditions and Assumption 1 part 2 for $C_i=D_iS_i$.
--
--   **Formalization Note** "Continuous density $f(\theta)>0$ for $\theta>0$" is read as continuity on $(0,1]$ (the paper's $F=\theta^z$, $z<1$, has a density unbounded at 0).
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 5, pp. 14–16 (PDF pp. 15–17); Appendix D.1, p. 23 (PDF p. 24)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-!
# Signaling tournaments

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Section 5, pp. 14–16
(PDF pp. 15–17), and Appendix D.1, p. 23 (PDF p. 24).

Agents are drawn from a universe `{1, 2, …}`; agent `i` has a multiplicative cost
`C_i = D_i · S_i` satisfying Assumption 1 part 2 on `Θ = [0, 1]`, a prize value `s_i > 0` and a
type distribution `F_i` on `[0, 1]` with continuous density `f_i(θ) > 0` for `θ > 0`; types are
independent. With `m` identical prizes awarded to the `m` highest inferred types, agent `i`'s
benefit from being perceived as type `θ` in a separating equilibrium is `s_i · P_{J,m}(θ)`, where
`J = {1, …, N} \ {i}` and `P_{J,m}(θ)` is the probability that at most `m − 1` opponents in `J`
have types above `θ`. Agent `i`'s waste ratio `W_i^{m,N}` is the waste ratio of this induced
single-agent game (`θ̄ = 1`), which is how the paper defines it (pp. 15–16).

**Formalization Note.**
* `IsTypeCDF F f`: `f` is integrable on `[0,1]`, `F(θ) = ∫₀^θ f` on `[0,1]`, `F(1) = 1`, and `f`
  is continuous and positive on `(0, 1]`. "Continuous density `f(θ) > 0` for `θ > 0`" is read as
  continuity on `(0, 1]`: the paper's own `F(θ) = θ^z` with `z < 1` (Section 5.1) has a density
  that is unbounded at `0`.
* `winProb J m F θ = Σ_{T ⊆ J, |T| < m} Π_{j∈T} (1 − F_j(θ)) Π_{j∈J\T} F_j(θ)`, the probability
  under independence that at most `m − 1` opponents exceed `θ`; for `m = 0` the sum is empty, so
  `P_{J,0} = 0` as on p. 23.
* The cost assumptions of agent `i` are bundled as `IsTournamentAgent`.
-/

/-- A type distribution of Section 5: a CDF `F` on `[0, 1]` with density `f`, continuous and
positive on `(0, 1]`. -/
def IsTypeCDF (F f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧ (∀ θ ∈ Icc (0 : ℝ) 1, F θ = ∫ t in (0 : ℝ)..θ, f t) ∧
  F 1 = 1 ∧ ContinuousOn f (Ioc 0 1) ∧ ∀ θ ∈ Ioc (0 : ℝ) 1, 0 < f θ

/-- `P_{J,m}(θ)`: the probability that at most `m − 1` opponents in `J`, with independent types
`θ_j ∼ F_j`, have types above `θ` (p. 23). -/
noncomputable def winProb (J : Finset ℕ) (m : ℕ) (F : ℕ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ T ∈ J.powerset.filter (fun T => T.card < m),
    (∏ j ∈ T, (1 - F j θ)) * ∏ j ∈ J \ T, F j θ

/-- The opponents `{1, …, N} \ {i}` of agent `i` in the tournament with agents `1, …, N`. -/
def opponents (N i : ℕ) : Finset ℕ := (Finset.Icc 1 N).erase i

/-- Agent `i`'s benefit `V_i(θ) = s_i · P_{J,m}(θ)` in the tournament with agents `1, …, N` and
`m` prizes, `J = {1, …, N} \ {i}` (pp. 15–16). -/
noncomputable def tournamentBenefit (s : ℝ) (F : ℕ → ℝ → ℝ) (N m i : ℕ) : ℝ → ℝ :=
  fun θ => s * winProb (opponents N i) m F θ

/-- The standing assumptions on one agent of Section 5 (pp. 14–15): prize value `s > 0`, type
distribution `F` with density `f` as in `IsTypeCDF`, and a multiplicative cost `D · S` with
`D : ℝ≥0 → ℝ≥0`, `S : [0,1] → ℝ>0 ∪ {∞}` satisfying Assumption 1 part 2 on `Θ = [0, 1]`. -/
def IsTournamentAgent (D : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (s : ℝ) (F f : ℝ → ℝ) : Prop :=
  0 < s ∧ IsTypeCDF F f ∧ (∀ a, 0 ≤ a → 0 ≤ D a) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, S θ ≠ 0) ∧
  CostAssumption 1 (mulCost D S)

end WastefulSignaling


