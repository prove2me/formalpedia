-- Prove2me | Definitions.hex_af.hex_e6.Def_DownstreamSwap_Thm3Guarantee
-- name    : DownstreamSwap_Thm3Guarantee
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:35.36307+00:00
-- url     : https://prove2.me/theorems/afe65575-e760-5f7a-88a8-d515577667ba
-- title:
--   The Theorem-3 (Noarov et al.) guarantee of an unbiased-prediction forecaster
-- statement:
--   The paper uses "the algorithm of Noarov et al. (2025)" only through its guarantee, Theorem 3 (p. 9). This item makes that guarantee a property of a forecaster.
--
--   For a forecaster $F$ whose round distributions $p_t$ are concentrated on a finite $\mathcal C_\epsilon$, a finite collection $\mathcal E$ of subsets of $\mathcal C_\epsilon$, a horizon $T$, $\epsilon$ and a constant $c_0$: $F$ **has the Theorem-3 guarantee** if along every transcript (forecasts in $\mathcal C_\epsilon$, outcomes in $C$), with $p_t$ computed from that transcript, for every $S\in\mathcal E$
--   $$\mathbb E_{\hat y'_t\sim p_t\ \text{indep.}}\Big\|\sum_t 1[\hat y'_t\in S](\hat y'_t-y_t)\Big\|_\infty\le c_0\big(\ln(d|\mathcal E|T)+\sqrt{\ln(d|\mathcal E|T)\,n_T(S)}+\epsilon T\big),\qquad n_T(S)=\sum_t p_t(S).$$
--
--   **Formalization Note** The expectation over independent draws is the finite sum over $\mathcal C_\epsilon^T$ weighted by $\prod_t p_t(\{z_t\})$. An algorithm whose $p_t$ depends only on past outcomes (as Theorem 3's algorithm) has the property along every transcript.
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Theorem 3, p. 9; Lemma 4, pp. 11, 21

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_dc.hex_19.Def_DownstreamSwap_Protocol

namespace DownstreamSwap

/-!
# The Theorem-3 guarantee of an unbiased-prediction forecaster

Rivkin, Deo-Campo Vuong, Kleinberg, Onyeze, Sinanaj and Tardos, *Improved Multi-Dimensional
Forecasting for Swap Regret*, arXiv:2606.29533v1, Theorem 3 (quoted from Noarov et al. 2025,
p. 9) and the setting of Lemmas 4 and 5 (pp. 11–12, restated p. 21). Printed page = PDF page.

The paper does not define "the algorithm of Noarov et al. (2025)"; it uses only its guarantee,
Theorem 3. `HasThm3Guarantee` turns that guarantee into a property of a forecaster, so that
Lemmas 4 and 5 can be stated for every forecaster that has it.

**Formalization Note.**
* `ghostBias Cε p y S` is `E_{ŷ'_t ∼ p_t independently} ‖∑_t 1[ŷ'_t ∈ S](ŷ'_t − y_t)‖_∞` for
  measures `p_t` concentrated on the finite set `Cε`: the expectation is the finite sum over all
  `z : Fin T → Cε` with weight `∏_t p_t({z_t})` (the product measure of the `p_t` restricted to
  `Cε^T`, which carries all its mass).
* `nT F π S = ∑_t p_t(S)` is the paper's `n_T(S) = E ∑_t 1[ŷ'_t ∈ S]`, with
  `p_t = roundDist F π t` the forecaster's round-`t` distribution along `π`.
* `HasThm3Guarantee C Cε E ε c₀ T F`: along **every** transcript `π` whose forecasts lie in `Cε`
  and whose outcomes lie in `C`, and for every `S ∈ E`,
  `ghostBias ≤ c₀ (ln(d|E|T) + √(ln(d|E|T) · n_T(S)) + εT)`, where `p_t` is computed from `π`.
  Theorem 3 (p. 9) states this for every outcome sequence chosen by the adversary, with the
  `O(·)` constant `c₀`; an algorithm whose `p_t` is a function of the past outcomes (as in Noarov
  et al.) has the property along every transcript. Requiring it only along transcripts with
  forecasts in `Cε` loses nothing, since realized forecasts lie in `Cε`.
-/

open MeasureTheory

/-- `E_{ŷ'_t ∼ p_t independently} ‖∑_t 1[ŷ'_t ∈ S](ŷ'_t − y_t)‖_∞` for measures `p_t`
concentrated on the finite set `Cε`. -/
noncomputable def ghostBias {d T : ℕ} (Cε : Finset (Fin d → ℝ)) (p : Fin T → Measure (Fin d → ℝ))
    (y : Fin T → (Fin d → ℝ)) (S : Set (Fin d → ℝ)) : ℝ := by
  classical
  exact ∑ z : Fin T → Cε, (∏ t, (p t {(z t : Fin d → ℝ)}).toReal) *
    ‖∑ t, (if (z t : Fin d → ℝ) ∈ S then (z t : Fin d → ℝ) - y t else 0)‖

/-- `n_T(S) = ∑_t p_t(S)` along the transcript `π` (p. 9), `p_t` the forecaster's round-`t`
distribution. -/
noncomputable def nT {d T : ℕ} (F : Strategy d) (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) : ℝ :=
  ∑ t, (roundDist F π t S).toReal

/-- The guarantee of Theorem 3 (p. 9) with constant `c₀`, for a forecaster `F` run for `T`
rounds with the collection `E` of subsets of `Cε`. -/
def HasThm3Guarantee {d : ℕ} (C : Set (Fin d → ℝ)) (Cε : Finset (Fin d → ℝ))
    (E : Finset (Set (Fin d → ℝ))) (ε c₀ : ℝ) (T : ℕ) (F : Strategy d) : Prop :=
  ∀ π : Fin T → (Fin d → ℝ) × (Fin d → ℝ), (∀ t, (π t).1 ∈ Cε ∧ (π t).2 ∈ C) →
    ∀ S ∈ E, ghostBias Cε (roundDist F π) (fun t => (π t).2) S ≤
      c₀ * (Real.log ((d : ℝ) * E.card * T) +
        Real.sqrt (Real.log ((d : ℝ) * E.card * T) * nT F π S) + ε * T)

end DownstreamSwap


