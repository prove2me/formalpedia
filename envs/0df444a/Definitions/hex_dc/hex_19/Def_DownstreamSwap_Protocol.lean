-- Prove2me | Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol
-- name    : DownstreamSwap_Protocol
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:45.830455+00:00
-- url     : https://prove2.me/theorems/dc19ddc7-b4eb-5a70-a31f-cf748fa82388
-- title:
--   Forecasters, adaptive randomized adversaries and the law of the transcript
-- statement:
--   The forecasting protocol of Section 1.1 (pp. 2–3).
--
--   1. A **strategy** in $\mathbb R^d$ is a family of kernels $\sigma_t$ from histories $\pi_t=((\hat y_s,y_s))_{s<t}$ to distributions on $\mathbb R^d$. A strategy *with values in* $C$ has Markov kernels whose measures give full mass to $C$. The forecaster (producing $\hat y_t$ from $\pi_{t-1}$) and the adaptive, randomized adversary (producing $y_t$ from $\pi_{t-1}$) are both strategies.
--   2. The **law of the transcript** $\pi_T$ under forecaster $F$ and adversary $A$: start from the empty history; given $\pi_{t}$, draw $\hat y\sim F_t(\pi_t)$ and $y\sim A_t(\pi_t)$ independently and append $(\hat y,y)$. The adversary sees the past transcript but not the current realized forecast.
--   3. $p_t$ (**round distribution**): the forecaster's distribution in round $t$ along a realized transcript.
--
--   **Formalization Note** The law is built with Mathlib's `Measure.compProd` and `Kernel.prod`; the append map is proved measurable in the module, so the pushforward is not the junk zero measure. History kernels lose no adversary against a forecaster without hidden state (the adversary's conditional output law given the history induces the same transcript law).
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Section 1.1, pp. 2–3; Theorems 4, 5, 7 and Lemma 4, pp. 9, 11, 13, 25

import Mathlib

namespace DownstreamSwap

/-!
# The forecasting protocol: forecasters, adversaries and the law of the transcript

Rivkin, Deo-Campo Vuong, Kleinberg, Onyeze, Sinanaj and Tardos, *Improved Multi-Dimensional
Forecasting for Swap Regret*, arXiv:2606.29533v1, Section 1.1 (pp. 2–3) and the statements of
Theorems 4, 5, 7 and Lemma 4 (pp. 9, 11, 13, 25). Printed page = PDF page.

**Formalization Note.**
* A history after `t` rounds is `Fin t → (Fin d → ℝ) × (Fin d → ℝ)`, entry `s` being the pair
  `(ŷ_s, y_s)`; this is the paper's `π_t`.
* A `Strategy d` is a family of kernels `σ t : π_t ↦ (distribution of the round-(t+1) point)`.
  Both the forecaster ("an algorithm that produces forecasts ŷ_t based on the transcript of past
  history π_{t−1}", p. 13) and the adaptive randomized adversary ("y_t may depend arbitrarily on
  past transcript π_{t−1}", p. 3) are strategies. `IsStrategyIn C σ` says every `σ t` is a Markov
  kernel whose measures give full mass to `C` (forecasts and outcomes lie in `C`).
* Given the history, the forecast and the outcome of a round are drawn **independently**
  (`Kernel.prod`): the adversary does not see the realized `ŷ_t` of the current round but may see
  all of `π_{t−1}` and knows the forecaster (it is quantified after it). Against a forecaster
  without hidden state (the algorithms the paper uses compute `p_t` from the history), an
  adversary with private memory induces the same transcript law as the history kernel of its
  conditional output laws, so history kernels lose no adversary.
* `law F A T` is the law of `π_T`: `law F A 0` is the point mass at the empty history, and
  `law F A (t+1)` draws `π_t ∼ law F A t`, then `(ŷ, y) ∼ F t π_t ⊗ A t π_t`, and appends the pair
  (`Fin.snoc`). The append map is measurable (`measurable_append` below), so `Measure.map` is not
  the junk zero measure; for Markov kernels `law F A T` is a probability measure.
* `roundDist F π t` is the forecaster's distribution `p_t` in round `t` (0-indexed) along the
  realized transcript `π`: the kernel `F t` applied to the first `t` entries of `π`.
-/

open MeasureTheory ProbabilityTheory

/-- A (randomized, history-dependent) strategy in `ℝ^d`: round `t` (0-indexed) draws a point from
the measure `σ t h`, where `h` is the history of the first `t` rounds. -/
def Strategy (d : ℕ) : Type :=
  (t : ℕ) → Kernel (Fin t → (Fin d → ℝ) × (Fin d → ℝ)) (Fin d → ℝ)

/-- `σ` is a strategy with values in `C`: every round kernel is Markov and gives full mass to `C`. -/
def IsStrategyIn {d : ℕ} (C : Set (Fin d → ℝ)) (σ : Strategy d) : Prop :=
  ∀ t, IsMarkovKernel (σ t) ∧ ∀ h, σ t h Cᶜ = 0

/-- Appending a round to a history is measurable. -/
theorem measurable_append {β : Type*} [MeasurableSpace β] (t : ℕ) :
    Measurable (fun p : (Fin t → β) × β => (Fin.snoc p.1 p.2 : Fin (t + 1) → β)) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The law of the transcript `π_T` when the forecaster `F` plays against the adversary `A`:
in each round the forecast `ŷ_t ∼ F t π_{t−1}` and the outcome `y_t ∼ A t π_{t−1}` are drawn
independently given the past transcript. -/
noncomputable def law {d : ℕ} (F A : Strategy d) :
    (T : ℕ) → Measure (Fin T → (Fin d → ℝ) × (Fin d → ℝ))
  | 0 => Measure.dirac (fun i => Fin.elim0 i)
  | T + 1 => ((law F A T) ⊗ₘ ((F T) ×ₖ (A T))).map
      (fun p => (Fin.snoc p.1 p.2 : Fin (T + 1) → (Fin d → ℝ) × (Fin d → ℝ)))

/-- The forecaster's round-`t` distribution `p_t` along the realized transcript `π`. -/
noncomputable def roundDist {d T : ℕ} (F : Strategy d)
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (t : Fin T) : Measure (Fin d → ℝ) :=
  F t (fun i : Fin t => π (Fin.castLE (Nat.le_of_lt t.isLt) i))

end DownstreamSwap


