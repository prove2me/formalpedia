-- Prove2me | Definitions.hex_3c.hex_77.Def_OLOBidRobust_Unknown
-- name    : OLOBidRobust_Unknown
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:24.18684+00:00
-- url     : https://prove2.me/theorems/3c770e84-938c-5070-b2f4-0608e8c67089
-- title:
--   Section 4.1-4.2 — α(t, δ), the empirical, interpolated and dominated empirical CDFs (7), and Algorithm 2
-- statement:
--   $\alpha(t,\delta)=\sqrt{\log(2/\delta)/(2t)}+1/(2t)$. From samples $V_1,\dots,V_t$ (distinct, in $(0,1)$): the empirical CDF $F_t$; $\tilde F_t$, the piecewise-linear interpolation of $(0,0)$, $(V_{(\ell)},(\ell-\tfrac12)/t)$ for $\ell\in[t]$ and $(1,1)$; and $\hat F_t(x)=\min\{1,\tilde F_t(x)+\alpha\}$ on $[0,1]$ (7). Algorithm 2: in round $t$ get $q_t$ from ALG, observe $V_t$, build $\hat F_t$ from $V_1,\dots,V_t$, bid with $s_t=s_{q_t,\hat F_t}$, observe $h_t$ and forward $g_t=\nabla_q u(q_t\mid\hat F_t,h_t)$.
--
--   **Formalization Note.** $\tilde F_t$ is set to the uniform CDF on the probability-zero event that the samples are not distinct in $(0,1)$. $\hat F_t$ is $0$ below $0$ and $1$ above $1$. Algorithm 2 uses $\alpha(t,\delta/T)$, as in the proof of Theorem 5 (p. 18); line 4's reference to (7) with $\alpha(t,\delta)$ is corrected.
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Section 4.1, p. 14 (PDF 16); Section 4.2, pp. 15-16 (PDF 17-18); proof of Theorem 5, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_b9.hex_bd.Def_OLOBidRobust_Known

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical

noncomputable section

namespace OLOBidRobust

/-! Value distribution estimation and Algorithm 2 (arXiv:2602.12253v2, Section 4.1, p. 14
(PDF 16) and Section 4.2, pp. 15-16 (PDF 17-18)). -/

/-- `α(t, δ) = ε(t, δ) + 1/(2t) = sqrt(log(2/δ)/(2t)) + 1/(2t)` (p. 15). -/
def alpha (t : ℕ) (δ : ℝ) : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * t)) + 1 / (2 * t)

/-- The samples are distinct and lie in `(0, 1)` (p. 15: a probability-one event when `F` is
absolutely continuous). -/
def SamplesGood {t : ℕ} (V : Fin t → ℝ) : Prop :=
  Function.Injective V ∧ ∀ i, V i ∈ Ioo (0 : ℝ) 1

/-- The empirical CDF `F_t(x) = (1/t) ∑_{ℓ ≤ t} 1[V_ℓ ≤ x]` (p. 15). -/
def empCDF {t : ℕ} (V : Fin t → ℝ) (x : ℝ) : ℝ :=
  (1 / (t : ℝ)) * ((Finset.univ.filter (fun i => V i ≤ x)).card : ℝ)

/-- The order statistics `V_(1) ≤ … ≤ V_(t)`. -/
def orderStats {t : ℕ} (V : Fin t → ℝ) : List ℝ :=
  (List.ofFn V).mergeSort (fun a b => decide (a ≤ b))

/-- Piecewise-linear interpolation through the knots `(x_0, y_0), (x_1, y_1), …` (listed with
increasing `x`): on `[x_k, x_{k+1}]` the value is `y_k + (y_{k+1} − y_k)(x − x_k)/(x_{k+1} − x_k)`. -/
def pwLin : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [a], _ => a.2
  | a :: b :: rest, x =>
      if x ≤ b.1 then a.2 + (b.2 - a.2) * (x - a.1) / (b.1 - a.1) else pwLin (b :: rest) x

/-- The `t + 2` knots `(0, 0)`, `(V_(ℓ), (ℓ − 1/2)/t)` for `ℓ ∈ [t]`, `(1, 1)` (p. 15). -/
def interpKnots {t : ℕ} (V : Fin t → ℝ) : List (ℝ × ℝ) :=
  (0, 0) :: ((orderStats V).mapIdx (fun l v => (v, ((l : ℝ) + 1 / 2) / t)) ++ [(1, 1)])

/-- The continuous interpolated empirical CDF `F̃_t` (p. 15): the piecewise-linear interpolation of
the knots `interpKnots V` when the samples are distinct and in `(0, 1)`; on the probability-zero
complement it is set to the uniform CDF `x` (any CDF would do). -/
def tildeF {t : ℕ} (V : Fin t → ℝ) (x : ℝ) : ℝ :=
  if SamplesGood V then pwLin (interpKnots V) x else x

/-- The dominated continuous empirical CDF (7), p. 15: `F̂_t(x) = min {1, F̃_t(x) + a}` on `[0, 1]`
(with `a = α(t, δ)` in (7)), extended by `0` on `(−∞, 0)` and `1` on `(1, ∞)`. -/
def hatF {t : ℕ} (V : Fin t → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ 1 then min 1 (tildeF V x + a) else 1

/-- The sample vector extended by `0` after round `T`. -/
def vExt {T : ℕ} (V : Fin T → ℝ) (n : ℕ) : ℝ := if h : n < T then V ⟨n, h⟩ else 0

/-- Algorithm 2's estimate in round `n + 1` (Lean round `n`): `F̂_{n+1}` of (7) built from
`V_1, …, V_{n+1}` (the current value included) with `α(n + 1, δ/T)`, as used in the proof of
Theorem 5 (p. 18). -/
def alg2HatF (T : ℕ) (δ : ℝ) (V : Fin T → ℝ) (n : ℕ) : ℝ → ℝ :=
  hatF (fun i : Fin (n + 1) => vExt V i.val) (alpha (n + 1) (δ / T))

/-- Algorithm 2's feedback (line 8): `g_t = ∇_q u(q_t | F̂_t, h_t)`. -/
def alg2Feedback (ε : ℝ) {K T : ℕ} (δ : ℝ) (V : Fin T → ℝ) (hs : Fin T → Fin (K + 1)) :
    ℕ → (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ :=
  fun n q => gradQ (alg2HatF T δ V n) ε q (hsExt hs n)

/-- Algorithm 2's bidding probabilities `q_t` (line 2). -/
def alg2Q (ε : ℝ) {K T : ℕ} (ALG : OLOAlg K) (δ : ℝ) (V : Fin T → ℝ)
    (hs : Fin T → Fin (K + 1)) (t : Fin T) : Fin (K + 1) → ℝ :=
  oloPlay ALG (alg2Feedback ε δ V hs) t.val

/-- Algorithm 2's gradient feedback `g_t = ∇_q u(q_t | F̂_t, h_t)` (line 8). -/
def alg2Grad (ε : ℝ) {K T : ℕ} (ALG : OLOAlg K) (δ : ℝ) (V : Fin T → ℝ)
    (hs : Fin T → Fin (K + 1)) (t : Fin T) : Fin (K + 1) → ℝ :=
  alg2Feedback ε δ V hs t.val (alg2Q ε ALG δ V hs t)

/-- Algorithm 2 (Bidding Algorithm for Unknown Value Distribution via OLO, p. 14): the strategy in
round `t` is `s_t = s_{q_t, F̂_t}` (line 5). It depends on `V_1, …, V_t` and `h_1, …, h_{t−1}`. -/
def alg2Strat (ε : ℝ) {K T : ℕ} (ALG : OLOAlg K) (δ : ℝ) (V : Fin T → ℝ)
    (hs : Fin T → Fin (K + 1)) (t : Fin T) : Strategy K :=
  sQ (alg2HatF T δ V t.val) (alg2Q ε ALG δ V hs t)

end OLOBidRobust


