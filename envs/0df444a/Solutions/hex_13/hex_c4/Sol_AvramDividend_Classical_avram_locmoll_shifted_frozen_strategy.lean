-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_shifted_frozen_strategy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:31:54.907513+00:00
-- url     : https://prove2.me/submissions/e07dac95-bac9-44f7-b75f-4a59d3bad88b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_03.hex_a6.Thm_AvramDividend_Classical_riskProcess_nonnegative_strictly_before_ruin
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Freeze the original strategy and add a positive reserve buffer before the clock. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e : ℝ) (hx : 0 ≤ x) (he : 0 < e)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (E : ℝ≥0 → Ω → ℝ) (hE : IsDividendStrategy 𝓕.rightCont E)
    (hEq : ∀ t ω, E t ω = D (min t (τ ω)) ω)
    (hRpre : ∀ ω t, t < τ ω → rightLimit E t ω = rightLimit D t ω)
    (hRpost : ∀ ω t, τ ω ≤ t → rightLimit E t ω = D (τ ω) ω) :
    IsAdmissibleLe Y (x+e) ⊤ E ∧
      (∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime Y (x+e) E ω) ∧
      (∀ ω t, t < τ ω → e ≤ x+e+Y.X t ω-rightLimit E t ω) := by
  have hp (ω : Ω) (t : ℝ≥0) (ht : t < τ ω) :
      (t : ℝ≥0∞) < ruinTime X x D ω :=
    lt_of_lt_of_le (by exact_mod_cast ht) (hτ ω)
  have hpre (ω : Ω) (t : ℝ≥0) (ht : t < τ ω) :
      e ≤ x+e+Y.X t ω-rightLimit E t ω := by
    have hj := hD.2 ω t (Or.inr (hp ω t ht))
    rw [hRpre ω t ht,hYX]
    unfold riskProcess at hj
    linarith
  have hle (ω : Ω) : (τ ω : ℝ≥0∞) ≤ ruinTime Y (x+e) E ω := by
    unfold ruinTime
    apply le_iInf
    intro t
    apply le_iInf
    intro ht
    by_contra! h
    have hlt : t < τ ω := by exact_mod_cast h
    have hpos := hpre ω t hlt
    have hR := dividendStrategy_le_rightLimit E hE ω t
    unfold riskProcess at ht
    linarith
  refine ⟨⟨⟨hE,?_⟩,fun _ _ _ => le_top⟩,hle,hpre⟩
  intro ω t ht
  by_cases h : t < τ ω
  · have hj := hD.2 ω t (Or.inr (hp ω t h))
    unfold riskProcess at *
    rw [hRpre ω t h,hEq t ω,min_eq_left h.le,hYX]
    linarith
  · have hge : τ ω ≤ t := le_of_not_gt h
    rw [hRpost ω t hge,hEq t ω,min_eq_right hge,sub_self]
    rcases ht with hzero | hbefore
    · subst t
      rw [riskProcess,Y.X_zero,hE.1]
      linarith
    · exact riskProcess_nonnegative_strictly_before_ruin Y (x+e) E ω t hbefore
