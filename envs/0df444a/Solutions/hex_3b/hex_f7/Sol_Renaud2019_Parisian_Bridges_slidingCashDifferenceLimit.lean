-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingCashDifferenceLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:27.850191+00:00
-- url     : https://prove2.me/submissions/cec2758a-7c4b-4bfb-8030-ff47e1e57a1f

import Theorems.hex_6f.hex_1c.Thm_Renaud2019_Parisian_Bridges_slidingChronologicalIntegratedLimit
import Theorems.hex_47.hex_2b.Thm_Renaud2019_Parisian_Bridges_slidingCashFubiniChange
import Theorems.hex_d1.hex_8d.Thm_Renaud2019_Parisian_Bridges_dividendLossIsMeanGradient
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section

open scoped Classical in
theorem solution (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d B R f : ℝ → ℝ) (hmX : Measurable X) (hmD : Measurable D)
    (hmR : Measurable R) (hd : Continuous d) (hB : Continuous B)
    (hf : ∀ z, HasDerivAt f (d z) z)
    (M : ℝ) (hM : 0 ≤ M) (hdb : ∀ y, ‖d y‖ ≤ M) (hBb : ∀ y, ‖B y‖ ≤ 1)
    (x T : ℝ) (hT : 0 < T)
    (S : Set ℝ) (hS : ∀ a b : ℝ, a ≤ b → b ∈ S → a ∈ S) (hmS : MeasurableSet S)
    (hSL : MeasurableSet {t : ℝ | ∀ s<t, s ∈ S})
    (hX : ∀ t ∈ Ioc (0:ℝ) T, ContinuousWithinAt X (Ici t) t)
    (hDl : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : ∀ t ∈ Ioc (0:ℝ) T, Tendsto D (𝓝[>] t) (𝓝 (R t)))
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hCell : ∀ n s, s ∈ Ioo (0:ℝ) T → μ.real (Ico s (s+h n)) = D (s+h n)-D s) :
    Tendsto (fun n => (∫ s in Ioo (0:ℝ) T,
      if s ∈ S then B s*(f (x+X (s+h n)-D s)-f (x+X (s+h n)-D (s+h n))) else 0)/(h n))
      atTop (𝓝 (∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, s ∈ S) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*D t+u*R t))) else 0) ∂μ)) := by
  classical
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
  have hV : V univ = 1 := by simp [V,Measure.restrict_apply,Real.volume_Ioo]
  letI : IsFiniteMeasure V := ⟨by rw [hV]; exact ENNReal.one_lt_top⟩
  let C (n : ℕ) (s u : ℝ) :=
    d (x + X (s+h n) - ((1-u)*D s+u*D (s+h n)))
  let A (n : ℕ) (s : ℝ) := if s ∈ S then B s*(∫ u, C n s u ∂V) else 0
  have hmC (n : ℕ) : Measurable (Function.uncurry (C n)) := by
    have hs : Measurable (fun z : ℝ × ℝ => z.1+h n) := measurable_fst.add_const _
    exact hd.measurable.comp
      ((measurable_const.add (hmX.comp hs)).sub
        (((measurable_const.sub measurable_snd).mul (hmD.comp measurable_fst)).add
          (measurable_snd.mul (hmD.comp hs))))
  have hmA (n : ℕ) : Measurable (A n) :=
    Measurable.ite hmS (hB.measurable.mul
      ((hmC n).stronglyMeasurable.integral_prod_right.measurable)) measurable_const
  have ha (n : ℕ) (s : ℝ) : ‖A n s‖ ≤ M := by
    by_cases hs : s ∈ S
    · change ‖(if s ∈ S then B s*(∫ u, C n s u ∂V) else 0)‖ ≤ M
      rw [if_pos hs,norm_mul]
      have hI : Integrable (fun u => ‖C n s u‖) V := by
        apply (integrable_const M).mono
          (((hmC n).comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        exact Eventually.of_forall (fun u => by simpa [Real.norm_eq_abs,abs_of_nonneg,hM] using hdb (x+X (s+h n)-((1-u)*D s+u*D (s+h n))))
      have hJ : (∫ u, ‖C n s u‖ ∂V) ≤ M := by
        refine (integral_mono hI (integrable_const M) (fun u => hdb _)).trans_eq ?_
        simp [Measure.real_def,hV]
      have hK := (norm_integral_le_integral_norm (μ := V) (C n s)).trans hJ
      exact (mul_le_mul (hBb s) hK (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [show A n s = 0 from if_neg hs]
      simpa only [Real.norm_eq_abs,abs_zero] using hM
  have hi (n : ℕ) : Integrable (fun z : ℝ × ℝ =>
      if z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ Ico z.1 (z.1+h n) then A n z.1 else 0)
      ((volume : Measure ℝ).prod μ) := by
    let J : Set (ℝ × ℝ) := (Ioo (0:ℝ) T) ×ˢ (univ : Set ℝ)
    have hJ : MeasurableSet J := measurableSet_Ioo.prod MeasurableSet.univ
    have hJf : ((volume : Measure ℝ).prod μ) J < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (measure_lt_top μ _)
    have hI : Integrable (J.indicator (fun _ => M)) ((volume : Measure ℝ).prod μ) := by
      rw [integrable_indicator_iff hJ]
      exact integrableOn_const hJf.ne
    have hAm : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ Ico z.1 (z.1+h n)} :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurableSet_le measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.add_const _)))
    apply hI.mono (Measurable.ite hAm ((hmA n).comp measurable_fst) measurable_const).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    by_cases hz : z.1 ∈ Ioo (0:ℝ) T ∧ z.2 ∈ Ico z.1 (z.1+h n)
    · rw [if_pos hz, indicator_of_mem (show z ∈ J from ⟨hz.1,trivial⟩)]
      exact (ha n z.1).trans (le_abs_self M)
    · rw [if_neg hz,norm_zero]; exact norm_nonneg (J.indicator (fun _ => M) z)
  have hn (n : ℕ) :
      (∫ s in Ioo (0:ℝ) T,
        if s ∈ S then B s*(f (x+X (s+h n)-D s)-f (x+X (s+h n)-D (s+h n))) else 0)/(h n) =
      ∫ t, (∫ v in Ioo (0:ℝ) 1, ∫ u, (if t-v*h n ∈ Ioo (0:ℝ) T ∧ t-v*h n ∈ S
        then B (t-v*h n)*d (x+X (t+(1-v)*h n)-
               ((1-u)*D (t-v*h n)+u*D (t+(1-v)*h n))) else 0) ∂V) ∂μ := by
    have H := Renaud2019.Parisian.Bridges.slidingCashFubiniChange μ (fun z => A n z.1) T (h n) (hh n) (hi n)
    have H' : (∫ s in Ioo (0:ℝ) T, (∫ t in Ico s (s+h n), A n s ∂μ)) =
        ∫ s in Ioo (0:ℝ) T,
          if s ∈ S then B s*(f (x+X (s+h n)-D s)-f (x+X (s+h n)-D (s+h n))) else 0 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      change (∫ t in Ico s (s+h n), A n s ∂μ) =
        if s ∈ S then B s*(f (x+X (s+h n)-D s)-f (x+X (s+h n)-D (s+h n))) else 0
      rw [setIntegral_const,smul_eq_mul,hCell n s hs]
      have L := Renaud2019.Parisian.Bridges.dividendLossIsMeanGradient f d hd hf
          (x+X (s+h n)) (D s) (D (s+h n))
      by_cases hS₀ : s ∈ S
      · rw [if_pos hS₀,show A n s = B s*(∫ u, C n s u ∂V) from if_pos hS₀,L]
        change _*(B s*_) = B s*(_*_)
        ring
      · rw [if_neg hS₀,show A n s = 0 from if_neg hS₀,mul_zero]
    rw [H'] at H
    rw [H,mul_div_cancel_left₀ _ (hh n).ne']
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    let s := t-v*h n
    have hs : s+h n = t+(1-v)*h n := by unfold s; ring
    change (if s ∈ Ioo (0:ℝ) T then A n s else 0) =
      ∫ u, (if s ∈ Ioo (0:ℝ) T ∧ s ∈ S then
        B s*d (x+X (t+(1-v)*h n)-((1-u)*D s+u*D (t+(1-v)*h n))) else 0) ∂V
    by_cases Hs : s ∈ Ioo (0:ℝ) T ∧ s ∈ S
    · rw [if_pos Hs.1,show A n s = B s*(∫ u,C n s u ∂V) from if_pos Hs.2]
      simp only [if_pos Hs]
      rw [← hs,← integral_const_mul]
    · by_cases Hs' : s ∈ Ioo (0:ℝ) T
      · have Hs'' : s ∉ S := fun H => Hs ⟨Hs',H⟩
        simp only [if_pos Hs',show A n s = 0 from if_neg Hs'',if_neg Hs,integral_zero]
      · simp only [if_neg Hs',if_neg Hs,integral_zero]
  simp_rw [hn]
  exact Renaud2019.Parisian.Bridges.slidingChronologicalIntegratedLimit h hh hlim X D d B R
    hmX hmD hmR hd hB M hM hdb hBb x T hT S hS hmS hSL hX hDl hDr μ
