-- Prove2me | solution 1 for MarketMakerAds.proof_theorem_1_step_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:16:12.950491+00:00
-- url     : https://prove2.me/submissions/dd129b9b-6e55-486a-ad82-71ee3d53dc16

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory
namespace MarketMakerAds

/-- **Proof of Theorem 1, Step 1 (pp.31, 33): `µ_lie = µ_truth − δ` and `Var_lie = Var_truth − ∆`.**
Cohen, Désir, Korula, Sivan, *Best of Both Worlds Ad Contracts*, SSRN 3088600, Appendix B,
Proof of Theorem 1, Step 1, p.31 (underbidding) and p.33 (overbidding): "µ_lie = µ_truth − δ and
Var_lie = Var_truth − ∆, where δ = ∫_{v'}^{v} (v − p) · h(p) · dp and
∆ = ∫_{v'}^{v} (v − p)² · h(p) · dp − 2 · δ · µ_truth + δ²."

A buyer with value `v` faces a clearing price `p ~ h` and reports `b` (the paper's `v'`). It wins
iff `p ∈ W`, where `W` is `{p < b}` or `{p ≤ b}` (either tie rule), and then pays `p`. Its payoff
is `X_lie(p) = v − p` on `W` and `0` otherwise; the truthful payoff is `X_truth(p) = (v − p)⁺`.

**Formalization Note** `δ` and `∆` are written as `∫ (X_truth − X_lie) dh` and
`∫ (X_truth² − X_lie²) dh − 2δµ_truth + δ²`; for `b < v` and `b > v` these are the printed
oriented integrals `∫_{v'}^{v}` (up to the tie at `p = b`, which the printed integrals over a
density ignore). The law `h` is any probability measure on `ℝ` whose negative part has a finite
second moment (the paper's `h` lives on `[0, ∞)`). The printed last display of Step 1 has a
duplicated factor `h(p)`, which is a typo. -/
theorem _root_.solution (h : Measure ℝ) [IsProbabilityMeasure h]
    (hneg : Integrable (fun p => (max (-p) 0) ^ 2) h)
    (v b : ℝ) (W : Set ℝ) (hW₁ : Set.Iio b ⊆ W) (hW₂ : W ⊆ Set.Iic b) :
    let Xt : ℝ → ℝ := fun p => max (v - p) 0
    let Xl : ℝ → ℝ := W.indicator fun p => v - p
    let μt := ∫ p, Xt p ∂h
    let μl := ∫ p, Xl p ∂h
    let Vt := ∫ p, (Xt p - μt) ^ 2 ∂h
    let Vl := ∫ p, (Xl p - μl) ^ 2 ∂h
    let δ := ∫ p, (Xt p - Xl p) ∂h
    let Δ := (∫ p, (Xt p ^ 2 - Xl p ^ 2) ∂h) - 2 * δ * μt + δ ^ 2
    μl = μt - δ ∧ Vl = Vt - Δ  := by
  intro Xt Xl μt μl Vt Vl δ Δ
  classical
  set N : ℝ → ℝ := fun p => max (-p) 0 with hN
  have hNnn : ∀ p, 0 ≤ N p := fun p => le_max_right _ _
  have hNm : Measurable N := by simp only [hN]; fun_prop
  have hNi : Integrable N h := by
    refine (integrable_const (1 : ℝ)).add hneg |>.mono' hNm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hNnn p)]
    have := hNnn p
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (N p - 1)]
  have hWm : MeasurableSet W := by
    by_cases hb : b ∈ W
    · have : W = Set.Iic b := by
        ext x
        constructor
        · intro hx; exact hW₂ hx
        · intro hx
          have hx' : x ≤ b := hx
          rcases hx'.lt_or_eq with hlt | heq
          · exact hW₁ hlt
          · rw [heq]; exact hb
      rw [this]; exact measurableSet_Iic
    · have : W = Set.Iio b := by
        ext x
        constructor
        · intro hx
          have hx' : x ≤ b := hW₂ hx
          rcases hx'.lt_or_eq with hlt | heq
          · exact hlt
          · exact absurd (heq ▸ hx) hb
        · intro hx; exact hW₁ hx
      rw [this]; exact measurableSet_Iio
  have hXtm : Measurable Xt := by simp only [Xt]; fun_prop
  have hXlm : Measurable Xl := by
    simp only [Xl]
    exact (measurable_const.sub measurable_id).indicator hWm
  have hXtb : ∀ p, ‖Xt p‖ ≤ |v| + N p := by
    intro p
    simp only [Xt, hN, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · have := le_abs_self v; have := le_max_left (-p) 0; linarith
    · have := abs_nonneg v; have := hNnn p; simp only [hN] at this; linarith
  have hXlb : ∀ p, ‖Xl p‖ ≤ (|v| + max b 0) + N p := by
    intro p
    simp only [Xl, Real.norm_eq_abs, Set.indicator]
    split_ifs with hp
    · have hpb : p ≤ b := hW₂ hp
      have h1 : |v - p| ≤ |v| + |p| := abs_sub _ _
      have h2 : |p| ≤ max b 0 + N p := by
        rcases le_or_gt 0 p with hp0 | hp0
        · rw [abs_of_nonneg hp0]; have := le_max_left b 0; have := hNnn p; linarith
        · rw [abs_of_neg hp0]; have : N p = -p := by simp only [hN]; exact max_eq_left (by linarith)
          rw [this]; have := le_max_right b 0; linarith
      linarith
    · simp only [abs_zero]
      have := abs_nonneg v; have := le_max_right b 0; have := hNnn p; linarith
  have hXti : Integrable Xt h :=
    ((integrable_const (|v|)).add hNi).mono' hXtm.aestronglyMeasurable (Filter.Eventually.of_forall hXtb)
  have hXli : Integrable Xl h :=
    ((integrable_const (|v| + max b 0)).add hNi).mono' hXlm.aestronglyMeasurable (Filter.Eventually.of_forall hXlb)
  have hsqb : ∀ (K : ℝ) (f : ℝ → ℝ), (∀ p, ‖f p‖ ≤ K + N p) → 0 ≤ K → ∀ p, ‖f p ^ 2‖ ≤ 2 * K ^ 2 + 2 * N p ^ 2 := by
    intro K f hf hK p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hf p
    rw [Real.norm_eq_abs] at h1
    have h2 : f p ^ 2 ≤ (K + N p) ^ 2 := by
      have := abs_nonneg (f p)
      nlinarith [sq_abs (f p)]
    nlinarith [sq_nonneg (K - N p)]
  have hXti2 : Integrable (fun p => Xt p ^ 2) h :=
    ((integrable_const (2 * |v| ^ 2)).add (hneg.const_mul 2)).mono' (hXtm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        have := hsqb (|v|) Xt (fun p => by have := hXtb p; simpa using this) (abs_nonneg v) p
        simpa [hN] using this)
  have hXli2 : Integrable (fun p => Xl p ^ 2) h :=
    ((integrable_const (2 * (|v| + max b 0) ^ 2)).add (hneg.const_mul 2)).mono' (hXlm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        have := hsqb (|v| + max b 0) Xl (fun p => hXlb p) (by positivity) p
        simpa [hN] using this)
  have hvar : ∀ (X : ℝ → ℝ), Integrable X h → Integrable (fun p => X p ^ 2) h → ∀ c : ℝ,
      ∫ p, (X p - c) ^ 2 ∂h = ∫ p, X p ^ 2 ∂h - 2 * c * ∫ p, X p ∂h + c ^ 2 := by
    intro X hX hX2 c
    have e : ∀ p, (X p - c) ^ 2 = X p ^ 2 - 2 * c * X p + c ^ 2 := fun p => by ring
    simp_rw [e]
    have hA : Integrable (fun p => X p ^ 2 - 2 * c * X p) h := hX2.sub (hX.const_mul _)
    rw [integral_add hA (integrable_const _), integral_sub hX2 (hX.const_mul _),
      integral_const_mul, integral_const]
    simp
  have hδ : δ = μt - μl := by
    simp only [δ, μt, μl]
    exact integral_sub hXti hXli
  have hsub : ∫ p, (Xt p ^ 2 - Xl p ^ 2) ∂h = ∫ p, Xt p ^ 2 ∂h - ∫ p, Xl p ^ 2 ∂h :=
    integral_sub hXti2 hXli2
  have hVt : Vt = ∫ p, Xt p ^ 2 ∂h - 2 * μt * μt + μt ^ 2 := hvar Xt hXti hXti2 μt
  have hVl : Vl = ∫ p, Xl p ^ 2 ∂h - 2 * μl * μl + μl ^ 2 := hvar Xl hXli hXli2 μl
  refine ⟨by rw [hδ]; ring, ?_⟩
  have hΔ : Δ = (∫ p, Xt p ^ 2 ∂h - ∫ p, Xl p ^ 2 ∂h) - 2 * δ * μt + δ ^ 2 := by
    simp only [Δ]; rw [hsub]
  rw [hVl, hVt, hΔ, hδ]
  ring


end MarketMakerAds

