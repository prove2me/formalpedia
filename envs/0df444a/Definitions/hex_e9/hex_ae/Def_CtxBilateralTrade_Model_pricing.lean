-- Prove2me | Definitions.hex_e9.hex_ae.Def_CtxBilateralTrade_Model_pricing
-- name    : CtxBilateralTrade_Model_pricing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:17.268793+00:00
-- url     : https://prove2.me/theorems/e9ae63e0-5322-559d-9536-99a85ede6eb6
-- title:
--   Contextual bilateral trade: instances, feedback, algorithms, runs, regret, budget balance
-- statement:
--   An instance in dimension $d$ consists of fixed vectors $s,b\in\mathbb B$ and contexts $x_t\in\mathbb B$ chosen in advance (oblivious adversary); $s_t=\langle s,x_t\rangle$, $b_t=\langle b,x_t\rangle$, with no relation imposed between $s_t$ and $b_t$. At round $t$ the learner posts $p_t$ to the seller and $q_t$ to the buyer (arbitrary reals); the trade happens iff $s_t\le p_t$ and $q_t\le b_t$. Two-bit feedback is $(\mathbf 1\{s_t\le p_t\},\mathbf 1\{q_t\le b_t\})$, one-bit feedback their product. A deterministic algorithm maps the contexts $x_0,\dots,x_t$ and the past feedback to $(p_t,q_t)$; the run is defined by recursion. A randomized algorithm is a probability space of seeds with a deterministic algorithm per seed, measurable in the seed. $\mathrm{GFT}_t(p,q)=\langle b-s,x_t\rangle\mathbf 1\{s_t\le p\}\mathbf 1\{q\le b_t\}$, $\mathrm{Profit}_t(p,q)=(q-p)\mathbf 1\{s_t\le p\}\mathbf 1\{q\le b_t\}$; the benchmark is $\sum_{t<T}(b_t-s_t)^+$; GFT (profit) regret is the benchmark minus $\sum_{t<T}\mathrm{GFT}_t(p_t,q_t)$ ($\mathrm{Profit}_t$); negative profit is $\sum_{t<T}\max\{0,-\mathrm{Profit}_t(p_t,q_t)\}$; per-round budget balance is $p_t\le q_t$ for all $t<T$; expected regret integrates over the seed.
-- source:
--   Cosson, Fusco, Gupta, Leonardi, Paes Leme and Russo, Contextual Online Bilateral Trade, arXiv:2602.12903v1, Section 2 (Model and Preliminaries, Budget Balance), pp. 5-6 (PDF pp. 6-7)

import Mathlib
import Definitions.hex_c9.hex_c9.Def_CtxBilateralTrade_Geom_steiner

open scoped RealInnerProductSpace

namespace CtxBilateralTrade

/-- An instance of contextual bilateral trade in dimension `d`, chosen in advance by an
oblivious adversary: the fixed unknown seller and buyer vectors `s, b ∈ 𝔹` and the context
sequence `x_t ∈ 𝔹` (rounds are indexed `t = 0, 1, …`; a horizon `T` uses rounds `0, …, T-1`).
Nothing relates `s` and `b`: rounds with `⟨s, x_t⟩ > ⟨b, x_t⟩` are allowed. -/
structure Instance (d : ℕ) where
  s : Euc d
  b : Euc d
  x : ℕ → Euc d
  s_mem : s ∈ unitBall d
  b_mem : b ∈ unitBall d
  x_mem : ∀ t, x t ∈ unitBall d

/-- Seller valuation `s_t = ⟨s, x_t⟩`. -/
noncomputable def Instance.sv {d : ℕ} (I : Instance d) (t : ℕ) : ℝ := ⟪I.s, I.x t⟫

/-- Buyer valuation `b_t = ⟨b, x_t⟩`. -/
noncomputable def Instance.bv {d : ℕ} (I : Instance d) (t : ℕ) : ℝ := ⟪I.b, I.x t⟫

/-- A feedback model with feedback alphabet `F`: the feedback observed when the prices
`(p, q)` (seller price `p`, buyer price `q`) are posted to a seller of valuation `sv` and a
buyer of valuation `bv`. -/
def FeedbackModel (F : Type) : Type := ℝ → ℝ → ℝ × ℝ → F

/-- Two-bit feedback `(1{s_t ≤ p_t}, 1{q_t ≤ b_t})`. -/
noncomputable def twoBit : FeedbackModel (Bool × Bool) :=
  fun sv bv pq => (decide (sv ≤ pq.1), decide (pq.2 ≤ bv))

/-- One-bit feedback `1{s_t ≤ p_t} · 1{q_t ≤ b_t}`: whether the trade happened. -/
noncomputable def oneBit : FeedbackModel Bool :=
  fun sv bv pq => decide (sv ≤ pq.1 ∧ pq.2 ≤ bv)

/-- A deterministic pricing algorithm for dimension `d` and feedback alphabet `F`: at round
`t` it maps the observable history (the contexts `x_0, …, x_t` and the feedback of rounds
`0, …, t-1`) to the posted prices `(p_t, q_t) ∈ ℝ²`. Its own past prices are functions of
this history. It never sees `s`, `b` or future contexts. -/
def DetAlgorithm (d : ℕ) (F : Type) : Type :=
  (t : ℕ) → (Fin (t + 1) → Euc d) → (Fin t → F) → ℝ × ℝ

/-- The feedback history of the first `t` rounds of the run of `A` on `I` under feedback
model `fb`, defined by recursion on `t`. -/
noncomputable def history {d : ℕ} {F : Type} (fb : FeedbackModel F) (A : DetAlgorithm d F)
    (I : Instance d) : (t : ℕ) → (Fin t → F)
  | 0 => Fin.elim0
  | t + 1 =>
      Fin.snoc (α := fun _ => F) (history fb A I t)
        (fb (I.sv t) (I.bv t) (A t (fun i => I.x i) (history fb A I t)))

/-- The prices `(p_t, q_t)` posted at round `t` of the run of `A` on `I`. -/
noncomputable def prices {d : ℕ} {F : Type} (fb : FeedbackModel F) (A : DetAlgorithm d F)
    (I : Instance d) (t : ℕ) : ℝ × ℝ :=
  A t (fun i => I.x i) (history fb A I t)

/-- The trade happens at round `t` under prices `(p, q)` iff `s_t ≤ p` and `q ≤ b_t`. -/
def Trades {d : ℕ} (I : Instance d) (t : ℕ) (pq : ℝ × ℝ) : Prop :=
  I.sv t ≤ pq.1 ∧ pq.2 ≤ I.bv t

/-- `GFT_t(p, q) = ⟨b - s, x_t⟩ · 1{⟨s, x_t⟩ ≤ p} · 1{q ≤ ⟨b, x_t⟩}`. -/
noncomputable def gft {d : ℕ} (I : Instance d) (t : ℕ) (pq : ℝ × ℝ) : ℝ := by
  classical
  exact if Trades I t pq then ⟪I.b - I.s, I.x t⟫ else 0

/-- `Profit_t(p, q) = (q - p) · 1{⟨s, x_t⟩ ≤ p} · 1{q ≤ ⟨b, x_t⟩}`. -/
noncomputable def profit {d : ℕ} (I : Instance d) (t : ℕ) (pq : ℝ × ℝ) : ℝ := by
  classical
  exact if Trades I t pq then pq.2 - pq.1 else 0

/-- The dynamic benchmark `∑_{t<T} (b_t - s_t)^+` (for both objectives). -/
noncomputable def benchmark {d : ℕ} (I : Instance d) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, max (I.bv t - I.sv t) 0

/-- Gain-from-trade regret `R_T(A, I) = ∑_{t<T} (b_t - s_t)^+ - ∑_{t<T} GFT_t(p_t, q_t)`. -/
noncomputable def gftRegret {d : ℕ} {F : Type} (fb : FeedbackModel F) (A : DetAlgorithm d F)
    (I : Instance d) (T : ℕ) : ℝ :=
  benchmark I T - ∑ t ∈ Finset.range T, gft I t (prices fb A I t)

/-- Profit regret `R_T(A, I) = ∑_{t<T} (b_t - s_t)^+ - ∑_{t<T} Profit_t(p_t, q_t)`. -/
noncomputable def profitRegret {d : ℕ} {F : Type} (fb : FeedbackModel F) (A : DetAlgorithm d F)
    (I : Instance d) (T : ℕ) : ℝ :=
  benchmark I T - ∑ t ∈ Finset.range T, profit I t (prices fb A I t)

/-- Negative profit `∑_{t<T} max{0, -Profit_t(p_t, q_t)}`. -/
noncomputable def negativeProfit {d : ℕ} {F : Type} (fb : FeedbackModel F)
    (A : DetAlgorithm d F) (I : Instance d) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, max 0 (-(profit I t (prices fb A I t)))

/-- Per-round budget balance on the run of `A` on `I` up to horizon `T`: `p_t ≤ q_t` for
every round `t < T`. -/
def BudgetBalanced {d : ℕ} {F : Type} (fb : FeedbackModel F) (A : DetAlgorithm d F)
    (I : Instance d) (T : ℕ) : Prop :=
  ∀ t < T, (prices fb A I t).1 ≤ (prices fb A I t).2

/-- A randomized pricing algorithm: a probability space `(Ω, P)` of internal seeds and, for
each seed, a deterministic algorithm. Prices depend measurably on the seed for every fixed
round and observable history, so that the regret of a run is a measurable function of the
seed. -/
structure RandAlgorithm (d : ℕ) (F : Type) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : @MeasureTheory.Measure Ω mΩ
  isProb : @MeasureTheory.IsProbabilityMeasure Ω mΩ P
  alg : Ω → DetAlgorithm d F
  measurable_alg : ∀ (t : ℕ) (c : Fin (t + 1) → Euc d) (h : Fin t → F),
    @Measurable Ω (ℝ × ℝ) mΩ _ (fun ω => alg ω t c h)

/-- Expected gain-from-trade regret `E[R_T(A, I)]` (expectation over the seed). -/
noncomputable def RandAlgorithm.expGftRegret {d : ℕ} {F : Type} (A : RandAlgorithm d F)
    (fb : FeedbackModel F) (I : Instance d) (T : ℕ) : ℝ :=
  letI := A.mΩ
  ∫ ω, gftRegret fb (A.alg ω) I T ∂A.P

/-- Expected profit regret `E[R_T(A, I)]` (expectation over the seed). -/
noncomputable def RandAlgorithm.expProfitRegret {d : ℕ} {F : Type} (A : RandAlgorithm d F)
    (fb : FeedbackModel F) (I : Instance d) (T : ℕ) : ℝ :=
  letI := A.mΩ
  ∫ ω, profitRegret fb (A.alg ω) I T ∂A.P

/-- The gain-from-trade regret of every run of `A` on `I` is integrable over the seed. -/
def RandAlgorithm.GftIntegrable {d : ℕ} {F : Type} (A : RandAlgorithm d F)
    (fb : FeedbackModel F) (I : Instance d) (T : ℕ) : Prop :=
  letI := A.mΩ
  MeasureTheory.Integrable (fun ω => gftRegret fb (A.alg ω) I T) A.P

/-- The profit regret of every run of `A` on `I` is integrable over the seed. -/
def RandAlgorithm.ProfitIntegrable {d : ℕ} {F : Type} (A : RandAlgorithm d F)
    (fb : FeedbackModel F) (I : Instance d) (T : ℕ) : Prop :=
  letI := A.mΩ
  MeasureTheory.Integrable (fun ω => profitRegret fb (A.alg ω) I T) A.P

end CtxBilateralTrade


