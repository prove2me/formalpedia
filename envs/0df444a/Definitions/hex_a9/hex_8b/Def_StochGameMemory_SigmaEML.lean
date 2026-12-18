-- Prove2me | Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML
-- name    : StochGameMemory_SigmaEML
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:53.699138+00:00
-- url     : https://prove2.me/theorems/a98b67c7-ed7e-5dea-b6db-c95f67978e56
-- title:
--   The memory-based strategy σ_{ε,M,λ} of Section 4: γ = 1 + ε/9, s = γ^m M, λ(s) = 1/(s ln² s), memory law and action rule
-- statement:
--   **The strategy $\sigma_{\varepsilon,M,\lambda}$** (§4, pp. 10-12, PDF 11-13). Parameters: $\varepsilon$, a threshold $M$ and a discount-rate function $\lambda$. Set $\gamma=1+\varepsilon/9$; memory $k\in\mathbb N$ stands for $s=\gamma^kM$; $m_1=0$; $s_i=\gamma^{m_i}M$, $\lambda_i=\lambda(s_i)$, $x_i=r(z_i,i_i,j_i)$, and $d_i=x_i-v_{\lambda_i}(z_{i+1})+\varepsilon/2$. The memory moves
--
--   - up ($s_{i+1}=\gamma s_i$) with probability $d_i/(s_i(\gamma-1))$ if $d_i>0$;
--   - down ($s_{i+1}=\gamma^{-1}s_i$) with probability $d_i/(s_i(\gamma^{-1}-1))$ if $d_i<0$ and $s_i>M$;
--   - and otherwise stays.
--
--   The law depends only on $(s_i,x_i,z_{i+1})$ and is stationary. The action rule plays at memory $k$ and state $z$ the strategy $x(\lambda(\gamma^kM))(z)$ of a selection $x$ of stationary strategies that are optimal in the discounted games. From p. 12 on, $\lambda(s)=1/(s\ln^2s)$ (`lamLog`).
--
--   `sec4Measure` is the joint law of plays and memories under this memory law, a time-independent action rule and an $(\overline m_t)$-based strategy of Player 2.
--
--   **Formalization Note.** The two printed probabilities lie in $[0,1]$ when $M(\gamma-1)\ge1+\varepsilon/2$ and $0\le r\le1$ (verified in `StochGameMemory_sanity`); the law clips them into $[0,1]$ so that it is defined for every parameter. Whenever the printed probabilities lie in $[0,1]$ (`Sec4LawIsProb`, which that premise implies) the clipping is inactive and the law is the printed one. Lemmas 1-2 assume `Sec4LawIsProb` and Lemma 4 quantifies over all $M$ beyond a threshold.
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, §4, pp. 10-12 (PDF 11-13)

import Mathlib
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- `γ = γ_ε = 1 + ε/9` (arXiv:2505.02623v1, §4, p. 10, PDF 11). -/
noncomputable def gammaEps (ε : ℝ) : ℝ := 1 + ε / 9

/-- The memory `k ∈ ℕ` is identified with `s = γ^k M` (§4, p. 10, PDF 11): `s_i = γ^{m_i} M`. -/
noncomputable def sOf (ε M : ℝ) (k : ℕ) : ℝ := gammaEps ε ^ k * M

/-- The discount-rate function `λ(s) = 1/(s ln² s)` of §4 (p. 12, PDF 13), used for `s > 1`. -/
noncomputable def lamLog (s : ℝ) : ℝ := 1 / (s * Real.log s ^ 2)

/-- The up-probability of the memory law of `σ_{ε,M,λ}` (§4, p. 10, PDF 11) as a function of the
drift `d = x_i − v_{λ_i}(z_{i+1}) + ε/2` and the memory `k = m_i`:
`P(s_{i+1} = γ s_i) = d / (s_i (γ − 1)) · 1{d > 0}`. -/
noncomputable def upFormula (ε M : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  if 0 < d then d / (sOf ε M k * (gammaEps ε - 1)) else 0

/-- The down-probability of the memory law of `σ_{ε,M,λ}` (§4, p. 10, PDF 11):
`P(s_{i+1} = γ^{-1} s_i) = d / (s_i (γ^{-1} − 1)) · 1{d < 0} · 1{s_i > M}`. -/
noncomputable def downFormula (ε M : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  if d < 0 ∧ M < sOf ε M k then d / (sOf ε M k * ((gammaEps ε)⁻¹ - 1)) else 0

/-- A real number clipped into `[0, 1]`, as a probability. -/
noncomputable def clipProb (x : ℝ) : NNReal :=
  ⟨max 0 (min 1 x), le_max_left _ _⟩

lemma clipProb_le_one (x : ℝ) : clipProb x ≤ 1 := by
  show max 0 (min 1 x) ≤ 1
  exact max_le zero_le_one (min_le_left _ _)

/-- A coin that shows `true` with probability `q ≤ 1`. -/
noncomputable def coin (q : NNReal) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (q : ENNReal) else 1 - (q : ENNReal)) (by
    have : (q : ENNReal) ≤ 1 := by exact_mod_cast hq
    simp [Fintype.univ_bool, add_tsub_cancel_of_le this])

namespace StochasticGame

variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]

/-- The drift `d_i = x_i − v_{λ_i}(z_{i+1}) + ε/2` of §4 (p. 10, PDF 11), with `x_i = r(z_i, i_i, j_i)`,
`s_i = γ^{m_i} M` and `λ_i = λ(s_i)` for the discount-rate function `lamf`. -/
noncomputable def drift (Γ : StochasticGame Z I J) (ε M : ℝ) (lamf : ℝ → ℝ) (z : Z) (k : ℕ)
    (a : I) (b : J) (z' : Z) : ℝ :=
  Γ.r z a b - Γ.discValue (lamf (sOf ε M k)) z' + ε / 2

/-- The printed memory law of `σ_{ε,M,λ}` (§4, p. 10, PDF 11) is a probability law: for every
memory `k`, state `z_i`, action pair and next state `z_{i+1}`, the printed up-probability
`d_i/(s_i(γ − 1))·1{d_i > 0}` and down-probability `d_i/(s_i(γ^{-1} − 1))·1{d_i < 0}·1{s_i > M}`
lie in `[0, 1]` (at most one of them is nonzero, so the stay-probability is then in `[0, 1]` too).
The paper defines `σ_{ε,M,λ}` by these conditional probabilities, so this is exactly the condition
under which `σ_{ε,M,λ}` exists; it holds for instance when `M(γ − 1) ≥ 1 + ε/2` and `0 ≤ r ≤ 1`. -/
def Sec4LawIsProb (Γ : StochasticGame Z I J) (ε M : ℝ) (lamf : ℝ → ℝ) : Prop :=
  ∀ (z : Z) (k : ℕ) (a : I) (b : J) (z' : Z),
    0 ≤ upFormula ε M k (Γ.drift ε M lamf z k a b z') ∧
      upFormula ε M k (Γ.drift ε M lamf z k a b z') ≤ 1 ∧
      0 ≤ downFormula ε M k (Γ.drift ε M lamf z k a b z') ∧
      downFormula ε M k (Γ.drift ε M lamf z k a b z') ≤ 1

/-- The memory law of `σ_{ε,M,λ}` (§4, p. 10, PDF 11): from memory `k = m_i`, given
`(s_i, x_i, z_{i+1})`, move to `k + 1` with probability `upFormula`, to `k − 1` with probability
`downFormula` (only when `d_i < 0` and `s_i > M`), and otherwise stay at `k`. It is stationary and
reads `z_i` only through `x_i = r(z_i, a_i)`.

**Formalization Note.** The two formulas are probabilities when `M(γ − 1) ≥ 1 + ε/2` and
`0 ≤ r ≤ 1` (verified in `Solutions/verification/StochGameMemory_sanity.lean`). The value is
clipped into `[0, 1]` (`clipProb`) so that the law is defined for every parameter; whenever the
printed probabilities lie in `[0, 1]` (`Sec4LawIsProb`, implied by that premise) the clipping is
inactive and the law is exactly the printed one. Lemmas 1-2 assume `Sec4LawIsProb`; Lemma 4
quantifies over `M` beyond a threshold. -/
noncomputable def sec4Update (Γ : StochasticGame Z I J) (ε M : ℝ) (lamf : ℝ → ℝ) :
    ℕ → Z → ℕ → I → J → Z → PMF ℕ :=
  fun _ z k a b z' =>
    let d := Γ.drift ε M lamf z k a b z'
    if 0 < d then
      (coin (clipProb (upFormula ε M k d)) (clipProb_le_one _)).map
        fun up => if up then k + 1 else k
    else if d < 0 ∧ M < sOf ε M k then
      (coin (clipProb (downFormula ε M k d)) (clipProb_le_one _)).map
        fun down => if down then k - 1 else k
    else PMF.pure k

/-- The action rule of `σ_{ε,M,λ}` (§4, p. 11, PDF 12): at memory `k` (so `s = γ^k M`) and state
`z`, play `x(λ(s))(z)`, where `x` is a selection of stationary strategies, `x(λ)` optimal in the
`λ`-discounted game. It is time-independent. -/
noncomputable def sec4Act (ε M : ℝ) (lamf : ℝ → ℝ) (x : ℝ → Z → PMF I) :
    StationaryMemStrategy Z I ℕ :=
  fun z k => x (lamf (sOf ε M k)) z

/-- The joint law `P_{σ,τ}` of plays and memories for `σ_{ε,M,λ}` (memory law `sec4Update`,
`m_1 = 0`) with a time-independent action rule `act`, against a strategy `τ` of Player 2 that
sees the whole public history, from the initial state `z₁` (§4, pp. 10-11, PDF 11-12). -/
noncomputable def sec4Measure (Γ : StochasticGame Z I J) (ε M : ℝ) (lamf : ℝ → ℝ)
    (act : StationaryMemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) :
    Measure (Play Z ℕ I J) :=
  Γ.playMeasure 0 (Γ.sec4Update ε M lamf) act.toStrategy τ z₁

end StochasticGame

end StochGameMemory


