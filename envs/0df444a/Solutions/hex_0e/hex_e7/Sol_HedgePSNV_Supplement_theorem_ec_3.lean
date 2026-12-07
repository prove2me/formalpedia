-- Prove2me | solution 1 for HedgePSNV.Supplement.theorem_ec_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:37:03.663489+00:00
-- url     : https://prove2.me/submissions/a6328859-0c21-4e9d-9b09-0a752b5533cd

import Mathlib
import Definitions.hex_f2.hex_35.Def_HedgePSNV_Supplement_PayoffAssumptions
import Definitions.hex_f7.hex_b6.Def_StochasticOrders_Multivariate_MultivariateOrder_v2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open HedgePSNV
open HedgePSNV.Supplement

/-- Theorem EC.3 (Extension of Topkis Theorem), arXiv:2201.01026v4, p.ec62: suppose `H_T(q,a)`
satisfies Assumption EC.1. Let `q*_i = min arg max_{q ≥ 0} E[H_T(q, A_i)]`, `i = 1, 2`. If
`A_1 ⪯ A_2`, then `q*_1 ≤ q*_2`.

Precisely: `A_1`, `A_2` are `ℝᴶ`-valued random vectors on probability spaces `(Ω₁, P₁)`,
`(Ω₂, P₂)` (possibly different) ordered in the usual multivariate stochastic order, and `q*_i`
is the least element (coordinatewise) of the set of maximizers of `q ↦ E[H_T(q, A_i)]` over
`q ≥ 0`; then `q*_1 ≤ q*_2` coordinatewise.

**Formalization Note** The least maximizers are hypotheses (`IsLeast`), not constructed: the
paper's existence argument (supermodularity and Topkis 1978, p.ec16) needs a compactness the
setting does not provide. The order is the published `MultivariateOrder` (v2), the paper's
upper-set order for random vectors on probability spaces (see Lemma EC.12). The expectations
are presupposed: `H(q, ·)` is Borel and `H(q, A_i)` integrable for `q ≥ 0`. The printed proof
differentiates `E[H_T(q, A)]`; no differentiability is assumed. -/
theorem solution {n J : ℕ} (H : (Fin n → ℝ) → (Fin J → ℝ) → ℝ)
    (hH : ∀ q : Fin n → ℝ, Measurable (H q)) (hEC1 : AssumptionEC1 H)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (A₁ : Ω₁ → Fin J → ℝ) (A₂ : Ω₂ → Fin J → ℝ)
    (hint₁ : ∀ q : Fin n → ℝ, 0 ≤ q → Integrable (fun ω => H q (A₁ ω)) P₁)
    (hint₂ : ∀ q : Fin n → ℝ, 0 ≤ q → Integrable (fun ω => H q (A₂ ω)) P₂)
    (q₁ q₂ : Fin n → ℝ)
    (hq₁ : IsLeast (orthantArgmax fun q => ∫ ω, H q (A₁ ω) ∂P₁) q₁)
    (hq₂ : IsLeast (orthantArgmax fun q => ∫ ω, H q (A₂ ω) ∂P₂) q₂)
    (hord : StochasticOrders.Multivariate.MultivariateOrder P₁ P₂ A₁ A₂) :
    q₁ ≤ q₂ := by
      obtain ⟨_, _, hsup, hID⟩ := hEC1
      have h1 : 0 ≤ q₁ := hq₁.1.1
      have h2 : 0 ≤ q₂ := hq₂.1.1
      have hj : 0 ≤ q₁ ⊔ q₂ := le_sup_of_le_left h1
      have hm : 0 ≤ q₁ ⊓ q₂ := le_inf h1 h2
      -- increasing differences in expectation
      have hφmono : Monotone (fun a => H (q₁ ⊔ q₂) a - H q₂ a) := by
        intro a b hab
        have := hID q₂ (q₁ ⊔ q₂) a b h2 le_sup_right hab
        simp only
        linarith
      have hφmeas : Measurable (fun a => H (q₁ ⊔ q₂) a - H q₂ a) :=
        (hH _).sub (hH _)
      have hord' := hord _ hφmeas hφmono ((hint₁ _ hj).sub (hint₁ _ h2))
        ((hint₂ _ hj).sub (hint₂ _ h2))
      rw [integral_sub (hint₁ _ hj) (hint₁ _ h2), integral_sub (hint₂ _ hj) (hint₂ _ h2)] at hord'
      have hmax2 := hq₂.1.2 _ hj
      have hmax1 := hq₁.1.2 _ hm
      -- supermodularity in expectation
      have hsm : (∫ ω, H q₁ (A₁ ω) ∂P₁) + ∫ ω, H q₂ (A₁ ω) ∂P₁ ≤
          (∫ ω, H (q₁ ⊔ q₂) (A₁ ω) ∂P₁) + ∫ ω, H (q₁ ⊓ q₂) (A₁ ω) ∂P₁ := by
        rw [← integral_add (hint₁ _ h1) (hint₁ _ h2), ← integral_add (hint₁ _ hj) (hint₁ _ hm)]
        exact integral_mono ((hint₁ _ h1).add (hint₁ _ h2)) ((hint₁ _ hj).add (hint₁ _ hm))
          (fun ω => hsup (A₁ ω) q₁ q₂ h1 h2)
      have hmem : q₁ ⊓ q₂ ∈ orthantArgmax fun q => ∫ ω, H q (A₁ ω) ∂P₁ := by
        refine ⟨hm, fun q' hq' => ?_⟩
        have := hq₁.1.2 q' hq'
        simp only at this hmax1 hmax2 ⊢
        linarith
      exact (hq₁.2 hmem).trans inf_le_right
