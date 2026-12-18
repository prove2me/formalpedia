-- Prove2me | Definitions.hex_76.hex_91.Def_StochGameMemory_BigMatch
-- name    : StochGameMemory_BigMatch
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:57.219577+00:00
-- url     : https://prove2.me/theorems/7691b341-61ab-5c2b-b6a2-0bb9e4000072
-- title:
--   The Big Match, pure (m_t)-based strategies of Player 2 and γ_n in Section 5
-- statement:
--   **The Big Match** (§5, p. 17, PDF 18; Introduction, p. 3, PDF 4). One non-absorbing state $z_0$ and two absorbing states $0^*$, $1^*$. Player 1 has actions $A$ (absorbing) and $C$ (continue), Player 2 has actions $0$ and $1$. In $z_0$: $r(C,0)=1$, $r(C,1)=0$ and $C$ stays in $z_0$; $A$ moves to $0^*$ against $0$ with $r(A,0)=0$, and to $1^*$ against $1$ with $r(A,1)=1$. The payoff is $0$ at $0^*$ and $1$ at $1^*$ forever. Play starts in $z_0$.
--
--   **Section 5 strategies** (pp. 17-18, PDF 18-19). A memory process in $\mathcal M_M$ has memories in an $M$-element set (`Fin M`) and may update with a clock: $\sigma_m(t,m_t,i_t,j_t,z_{t+1})$. Player 1's $(m_t)$-based strategy plays $\sigma_\alpha(t,z_t,m_t)$. A **pure $(m_t)$-based strategy** of Player 2 picks an action as a deterministic function of $(t,z_t,m_t)$ (in $z_0$, the paper's map $\mathbb N\times[M]\to\{0,1\}$).
--
--   $\gamma_n(\sigma,\tau)=E_{\sigma,\tau}\frac1n\sum_{t=1}^nr_t$ and $r_t^\tau=E_{\sigma,\tau}r_t$.
--
--   **Formalization Note.** The Big Match is an instance of the general `StochasticGame`, so $\gamma_n$ is the same object as in Section 3. Player 2's actions are `Fin 2`.
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, §5, pp. 17-18 (PDF 18-19)

import Mathlib
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- The states of the Big Match (arXiv:2505.02623v1, §5, p. 17, PDF 18; Introduction, p. 3,
PDF 4): the non-absorbing state `z₀` (`live`) and the absorbing states `0*` and `1*`. -/
inductive BMState
  | live
  | abs0
  | abs1
  deriving DecidableEq

/-- Player 1's actions in the Big Match: `A` (absorbing) and `C` (continue). -/
inductive BMAct
  | A
  | C
  deriving DecidableEq

instance : Fintype BMState :=
  ⟨{BMState.live, BMState.abs0, BMState.abs1}, fun z => by cases z <;> simp⟩

instance : Fintype BMAct :=
  ⟨{BMAct.A, BMAct.C}, fun a => by cases a <;> simp⟩

instance : Nonempty BMState := ⟨BMState.live⟩
instance : Nonempty BMAct := ⟨BMAct.C⟩

/-- The Big Match (§5, p. 17, PDF 18) as a stochastic game; Player 2's actions are `0, 1 : Fin 2`.
In `z₀`: `r(C, 0) = 1`, `r(C, 1) = 0` and `C` stays in `z₀`; `A` moves to `0*` against `0` with
`r(A, 0) = 0` and to `1*` against `1` with `r(A, 1) = 1`. The payoff is `0` in every stage at
`0*` and `1` at `1*`. -/
noncomputable def bigMatch : StochasticGame BMState BMAct (Fin 2) where
  r := fun z a b =>
    match z, a with
    | .live, .C => if b = 0 then 1 else 0
    | .live, .A => if b = 0 then 0 else 1
    | .abs0, _ => 0
    | .abs1, _ => 1
  p := fun z a b =>
    match z, a with
    | .live, .C => PMF.pure .live
    | .live, .A => PMF.pure (if b = 0 then .abs0 else .abs1)
    | .abs0, _ => PMF.pure .abs0
    | .abs1, _ => PMF.pure .abs1

/-- A pure `(m_t)`-based strategy of Player 2 in the Big Match (§2.2, p. 7, PDF 8; proof of
Lemma 5, p. 18, PDF 19): its action at stage `t` is a deterministic function of `(t, z_t, m_t)`.
In `z₀` this is the paper's map `ℕ × [M] → {0, 1}`; actions in `0*`, `1*` do not matter. -/
abbrev PureMemStrategy (M : ℕ) : Type := ℕ → BMState → Fin M → Fin 2

/-- A pure `(m_t)`-based strategy of Player 2 as a strategy on public histories: at stage
`t = (number of completed stages) + 1` it plays `τ(t, z_t, m_t)`. -/
noncomputable def PureMemStrategy.toP2 {M : ℕ} (τ : PureMemStrategy M) :
    P2Strategy BMState (Fin M) BMAct (Fin 2) :=
  fun h => PMF.pure (τ (h.1.length + 1) h.2.1 h.2.2)

/-- The law of plays in the Big Match, from `z₀`, for a memory process `σm` in `𝓜_M` (memories
in `Fin M`, possibly time-dependent updating `σ_m(t, m_t, i_t, j_t, z_{t+1})`), initial memory
`m₁`, an `(m_t)`-based strategy `σα` of Player 1 (mixed action `σ_α(t, z_t, m_t)`) and a strategy
`τ` of Player 2 (§5, pp. 17-18, PDF 18-19). -/
noncomputable def bmMeasure {M : ℕ} (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (σα : MemStrategy BMState BMAct (Fin M)) (τ : P2Strategy BMState (Fin M) BMAct (Fin 2)) :
    Measure (Play BMState (Fin M) BMAct (Fin 2)) :=
  bigMatch.strictPlayMeasure m₁ σm σα τ .live

/-- `γ_n(σ, τ) = E_{σ,τ} (1/n) Σ_{t=1}^n r_t` in the Big Match (§5, p. 17, PDF 18). -/
noncomputable def bmGamma {M : ℕ} (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (σα : MemStrategy BMState BMAct (Fin M)) (τ : P2Strategy BMState (Fin M) BMAct (Fin 2))
    (n : ℕ) : ℝ :=
  gammaN bigMatch (bmMeasure m₁ σm σα τ) n

/-- `r^i_t = E_{σ,τ} r_t`, the expected stage-`t` payoff in the Big Match (Lemma 5 (34), p. 17,
PDF 18). -/
noncomputable def bmStageExp {M : ℕ} (m₁ : Fin M)
    (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M)) (σα : MemStrategy BMState BMAct (Fin M))
    (τ : P2Strategy BMState (Fin M) BMAct (Fin 2)) (t : ℕ) : ℝ :=
  ∫ ω, stagePayoff bigMatch ω t ∂(bmMeasure m₁ σm σα τ)

end StochGameMemory


