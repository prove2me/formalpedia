-- Prove2me | solution 1 for MarketMakerAds.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:05:58.121616+00:00
-- url     : https://prove2.me/submissions/b7d70df7-7888-43d4-9cd3-a544b28ed511

import Mathlib
import Definitions.hex_58.hex_79.Def_MarketMakerAds_buysMM

open MeasureTheory

open MarketMakerAds

/-- **Theorem 2 (Market-Maker Equilibrium Monotonicity), p.16.**
Cohen, Désir, Korula, Sivan, *Best of Both Worlds Ad Contracts*, SSRN 3088600, Theorem 2, p.16
(restated p.34): "Under both the CARA and Mean-variance models, in any two-period equilibrium
induced by a Market-Maker price p_M, if there exists a value ṽ such that buyers with valuation ṽ
purchase the Market-Maker contract in P1 (rather than waiting to participate in the auction in
P2), all buyers with valuations v ≥ ṽ will also purchase the Market-Maker contract in P1."

For every law `h` of the auction clearing price, every Market-Maker price `p_M` and every risk
model with `β ≥ 0` (resp. `α ≥ 0`): if a buyer with value `ṽ` (`vt`) buys the contract, so does every
buyer with value `v ≥ ṽ`.

**Formalization Note** "In any two-period equilibrium" is encoded as "for every clearing-price
law `h`": the proof (p.34) uses nothing about the equilibrium beyond the law of the clearing price
it induces. As in Remark 1 (p.16), the contract is assumed to deliver. `h` is any probability law on
`ℝ` whose negative part has a finite second moment; the paper assumes a density. -/
theorem solution (m : RiskModel) (hm : m.IsNonneg) (h : Measure ℝ) [IsProbabilityMeasure h]
    (hneg : Integrable (fun p => (max (-p) 0) ^ 2) h) (pM vt v : ℝ)
    (hbuy : buysMM m h pM vt) (hv : vt ≤ v) :
    buysMM m h pM v := by
      obtain ⟨hp, hU⟩ := hbuy
      refine ⟨hp.trans hv, ?_⟩
      have hint : ∀ a b : ℝ, Integrable (fun p : ℝ => max (a - p) 0 - b) h := by
        intro a b
        refine Integrable.mono' (g := fun p => (|a| + |b| + 1) + (max (-p) 0) ^ 2)
          ((integrable_const _).add hneg) (by fun_prop) ?_
        refine Filter.Eventually.of_forall (fun p => ?_)
        simp only [Real.norm_eq_abs]
        have h1 : max (-p) 0 ≤ 1 + (max (-p) 0) ^ 2 := by nlinarith [sq_nonneg (max (-p) 0 - 1)]
        have h2 : |max (a - p) 0| ≤ |a| + max (-p) 0 := by
          rw [abs_le]; constructor
          · have := le_max_right (a - p) 0; have := abs_nonneg a; have := le_max_right (-p) 0; linarith
          · apply max_le
            · have := le_abs_self a; have := le_max_left (-p) 0; linarith
            · have := abs_nonneg a; have := le_max_right (-p) 0; linarith
        calc |max (a - p) 0 - b| ≤ |max (a - p) 0| + |b| := abs_sub _ _
          _ ≤ _ := by linarith
      have hint0 : ∀ a : ℝ, Integrable (fun p : ℝ => max (a - p) 0) h := by
        intro a; simpa using hint a 0
      have hint2 : ∀ a b : ℝ, Integrable (fun p : ℝ => (max (a - p) 0 - b) ^ 2) h := by
        intro a b
        refine Integrable.mono' (g := fun p => 3 * ((a ^ 2 + b ^ 2) + (max (-p) 0) ^ 2))
          (((integrable_const _).add hneg).const_mul 3) (by fun_prop) ?_
        refine Filter.Eventually.of_forall (fun p => ?_)
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _)]
        have h2 : |max (a - p) 0| ≤ |a| + max (-p) 0 := by
          rw [abs_le]; constructor
          · have := le_max_right (a - p) 0; have := abs_nonneg a; have := le_max_right (-p) 0; linarith
          · apply max_le
            · have := le_abs_self a; have := le_max_left (-p) 0; linarith
            · have := abs_nonneg a; have := le_max_right (-p) 0; linarith
        have h3 : |max (a - p) 0 - b| ≤ |a| + |b| + max (-p) 0 := by
          calc |max (a - p) 0 - b| ≤ |max (a - p) 0| + |b| := abs_sub _ _
            _ ≤ _ := by linarith
        have h4 : (max (a - p) 0 - b) ^ 2 ≤ (|a| + |b| + max (-p) 0) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
        have := le_max_right (-p) 0
        nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|), sq_nonneg (|a| - max (-p) 0),
          sq_nonneg (|b| - max (-p) 0)]
      -- X' ≤ X + (v - vt)
      have hX : ∀ p : ℝ, max (v - p) 0 ≤ max (vt - p) 0 + (v - vt) := by
        intro p
        apply max_le
        · have := le_max_left (vt - p) 0; linarith
        · have := le_max_right (vt - p) 0; linarith
      have hXge : ∀ p : ℝ, max (vt - p) 0 ≤ max (v - p) 0 := fun p =>
        max_le_max (by linarith) le_rfl
      cases m with
      | meanVariance β =>
        have hβ : 0 ≤ β := hm
        simp only [UA, Ubuy, riskUtility] at hU ⊢
        set M := ∫ p, max (vt - p) 0 ∂h with hM
        set M' := ∫ p, max (v - p) 0 ∂h with hM'
        have hM0 : 0 ≤ M := integral_nonneg (fun p => le_max_right _ _)
        have h1 : M' ≤ M + (v - vt) := by
          have := integral_mono (hint0 v) ((hint0 vt).add (integrable_const (v - vt))) hX
          simp only [Pi.add_apply] at this
          rw [integral_add (hint0 vt) (integrable_const _), integral_const] at this
          simpa using this
        have hprod : ∀ p : ℝ, 0 ≤ (max (vt - p) 0 - M) * (max (v - p) 0 - max (vt - p) 0 - (v - vt)) := by
          intro p
          rcases le_or_gt p (vt - M) with hpc | hpc
          · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
            nlinarith
          · apply mul_nonneg_of_nonpos_of_nonpos
            · have : max (vt - p) 0 ≤ M := max_le (by linarith) hM0
              linarith
            · have := hX p; linarith
        have hpt : ∀ p : ℝ, (max (vt - p) 0 - M) ^ 2 + 2 * ((v - vt) - (M' - M)) * (max (vt - p) 0 - M)
            ≤ (max (v - p) 0 - M') ^ 2 := by
          intro p
          nlinarith [hprod p, sq_nonneg ((max (v - p) 0 - M') - (max (vt - p) 0 - M))]
        have h2 : ∫ p, (max (vt - p) 0 - M) ^ 2 ∂h ≤ ∫ p, (max (v - p) 0 - M') ^ 2 ∂h := by
          have := integral_mono ((hint2 vt M).add ((hint vt M).const_mul (2 * ((v - vt) - (M' - M)))))
            (hint2 v M') hpt
          simp only [Pi.add_apply] at this
          rw [integral_add (hint2 vt M) ((hint vt M).const_mul _), integral_const_mul,
            integral_sub (hint0 vt) (integrable_const _), integral_const] at this
          simp only [probReal_univ, smul_eq_mul, one_mul] at this
          have e : (∫ a, max (vt - a) 0 ∂h) - M = 0 := sub_eq_zero.mpr hM.symm
          rw [e, mul_zero, add_zero] at this
          exact this
        nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
      | cara α =>
        have hα : 0 ≤ α := hm
        simp only [UA, Ubuy, riskUtility] at hU ⊢
        have hE : ∀ a : ℝ, Integrable (fun p : ℝ => Real.exp (-(α * max (a - p) 0))) h := by
          intro a
          refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
          refine Filter.Eventually.of_forall (fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_one_iff.mpr
          have := le_max_right (a - p) 0
          nlinarith
        rw [integral_sub (integrable_const _) (hE vt), integral_const] at hU
        rw [integral_sub (integrable_const _) (hE v), integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul] at hU ⊢
        have hpt : ∀ p : ℝ, Real.exp (-(α * (v - vt))) * Real.exp (-(α * max (vt - p) 0))
            ≤ Real.exp (-(α * max (v - p) 0)) := by
          intro p
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have := hX p
          nlinarith
        have := integral_mono ((hE vt).const_mul _) (hE v) hpt
        rw [integral_const_mul] at this
        have hk : Real.exp (-(α * (v - pM))) = Real.exp (-(α * (v - vt))) * Real.exp (-(α * (vt - pM))) := by
          rw [← Real.exp_add]; ring_nf
        have : Real.exp (-(α * (v - pM))) ≤ ∫ p, Real.exp (-(α * max (v - p) 0)) ∂h := by
          rw [hk]
          refine le_trans ?_ this
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        linarith
