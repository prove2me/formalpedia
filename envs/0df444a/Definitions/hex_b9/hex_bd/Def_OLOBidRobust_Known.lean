-- Prove2me | Definitions.hex_b9.hex_bd.Def_OLOBidRobust_Known
-- name    : OLOBidRobust_Known
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:49.470879+00:00
-- url     : https://prove2.me/theorems/b9bdbc5d-b39b-5568-a004-263f89e7d774
-- title:
--   Section 2.2 and 3.4 — deterministic OLO algorithms over the simplex, their regret bound against ℓ∞ ≤ 1 utilities, and Algorithm 1
-- statement:
--   An OLO algorithm over $Q=\Delta_{K+1}$ maps the history $g_1,\dots,g_{t-1}\in\mathbb R^{K+1}$ of gain vectors to $q_t\in Q$. It has regret at most $B$ over $T$ rounds against bounded utilities when $\max_{q\in Q}\sum_{t\le T}\langle g_t,q-q_t\rangle\le B$ for every sequence with $\|g_t\|_\infty\le1$. Algorithm 1 (known $F$): in round $t$ get $q_t$ from ALG, bid with $A_t=s_{q_t}$ (bid $b_i$ when $V_t\in(F^-(\sum_{\ell\le i}q_{t,\ell}),F^-(\sum_{\ell\le i+1}q_{t,\ell})]$), observe $h_t$ and forward $\nabla_q u(q_t\mid F,h_t)$ to ALG.
--
--   **Formalization Note.** The learner is deterministic; the run is defined on each competing-bid sequence, so $A_t$ depends on $h_1,\dots,h_{t-1}$ only.
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Section 2.2, p. 8 (PDF 10); Section 3.4, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical

noncomputable section

namespace OLOBidRobust

/-! Online linear optimization over the simplex and Algorithm 1 (arXiv:2602.12253v2, Section 2.2,
p. 8 (PDF 10) and Section 3.4, p. 12 (PDF 14)). -/

/-- A deterministic online linear optimization (OLO) algorithm over `Q = Δ_{K+1}`: from the history
`[g_1, …, g_{t−1}]` of utility (gain) vectors it outputs `q_t ∈ Q`. -/
structure OLOAlg (K : ℕ) where
  /-- `q_t = next [g_1, …, g_{t−1}]` -/
  next : List (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ
  next_mem : ∀ gs, next gs ∈ stdSimplex ℝ (Fin (K + 1))

/-- `ALG` has regret at most `B` over `T` rounds against bounded utilities (`ℓ_∞`-norm `≤ 1`)
(p. 12): for every sequence `g_1, …, g_T ∈ ℝ^{K+1}` with `‖g_t‖_∞ ≤ 1`, the plays
`q_t = ALG(g_1, …, g_{t−1})` satisfy `max_{q ∈ Q} ∑_t ⟨g_t, q − q_t⟩ ≤ B`. Since `ALG` is
deterministic, this also covers adaptively chosen sequences. -/
def HasRegretBound {K : ℕ} (ALG : OLOAlg K) (T : ℕ) (B : ℝ) : Prop :=
  ∀ gs : Fin T → Fin (K + 1) → ℝ, (∀ t j, |gs t j| ≤ 1) →
    ∀ q ∈ stdSimplex ℝ (Fin (K + 1)),
      ∑ t : Fin T, ∑ j, gs t j *
        (q j - ALG.next (List.ofFn (fun i : Fin t.val => gs ⟨i.val, by omega⟩)) j) ≤ B

/-- The feedback history when `ALG` is run with the feedback rule `fb` (round `n` (0-based), play
`q`) ↦ gain vector: `oloHist n = [g_1, …, g_n]` with `g_{n+1} = fb n (ALG.next (oloHist n))`. -/
def oloHist {K : ℕ} (ALG : OLOAlg K) (fb : ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ) :
    ℕ → List (Fin (K + 1) → ℝ)
  | 0 => []
  | n + 1 => oloHist ALG fb n ++ [fb n (ALG.next (oloHist ALG fb n))]

/-- The play of `ALG` in round `n` (0-based) under the feedback rule `fb`. -/
def oloPlay {K : ℕ} (ALG : OLOAlg K) (fb : ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ) (n : ℕ) :
    Fin (K + 1) → ℝ :=
  ALG.next (oloHist ALG fb n)

/-- The competing-bid sequence extended by `b_0` after round `T` (only rounds `< T` are used). -/
def hsExt {K T : ℕ} (hs : Fin T → Fin (K + 1)) (n : ℕ) : Fin (K + 1) :=
  if h : n < T then hs ⟨n, h⟩ else 0

/-- Algorithm 1's feedback (p. 12, line 6): `∇_q u(q_t | F, h_t)`. -/
def alg1Feedback (F : ℝ → ℝ) (ε : ℝ) {K T : ℕ} (hs : Fin T → Fin (K + 1)) :
    ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ :=
  fun n q => gradQ F ε q (hsExt hs n)

/-- Algorithm 1's bidding probabilities `q_t` (line 2) on the competing-bid sequence `hs`. -/
def alg1Q (F : ℝ → ℝ) (ε : ℝ) {K T : ℕ} (ALG : OLOAlg K) (hs : Fin T → Fin (K + 1)) (t : Fin T) :
    Fin (K + 1) → ℝ :=
  oloPlay ALG (alg1Feedback F ε hs) t.val

/-- Algorithm 1 (Bidding with Known Value Distribution via OLO, p. 12): in round `t` the strategy is
`A_t = s_{q_t}` (bid `b_i` iff `V_t ∈ (F⁻(∑_{ℓ≤i} q_{t,ℓ}), F⁻(∑_{ℓ≤i+1} q_{t,ℓ})]`, line 4), and
`ALG` receives `∇_q u(q_t | F, h_t)`. `A_t` depends on `h_1, …, h_{t−1}` only. -/
def alg1Strat (F : ℝ → ℝ) (ε : ℝ) {K T : ℕ} (ALG : OLOAlg K) :
    Fin T → (Fin T → Fin (K + 1)) → Strategy K :=
  fun t hs => sQ F (alg1Q F ε ALG hs t)

end OLOBidRobust


