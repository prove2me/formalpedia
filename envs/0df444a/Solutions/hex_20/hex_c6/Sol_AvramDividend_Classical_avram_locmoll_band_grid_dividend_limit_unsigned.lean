-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_grid_dividend_limit_unsigned
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:27:49.715144+00:00
-- url     : https://prove2.me/submissions/70a2397f-c6fd-4418-997e-29848bef3aba

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Theorems.hex_6e.hex_3b.Thm_AvramDividend_Classical_avram_gledger87_original_strict_rightlimit_le_later_dividend
import Theorems.hex_6d.hex_0c.Thm_AvramDividend_Classical_avram_locmoll_band_atomic_cash_summable
import Theorems.hex_66.hex_34.Thm_AvramDividend_Classical_avram_locmoll_band_cash_real_discount_integral
import Theorems.hex_19.hex_d8.Thm_AvramDividend_Classical_avram_locmoll_band_cell_cost_exact
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_d5.hex_ee.Thm_AvramDividend_Classical_avram_locmoll_band_clock_le_ruin
import Theorems.hex_2b.hex_a9.Thm_AvramDividend_Classical_avram_locmoll_band_compact_secant
import Theorems.hex_3f.hex_5b.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_initial_mass
import Theorems.hex_d2.hex_02.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_finite
import Theorems.hex_0f.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_prepost
import Theorems.hex_99.hex_0d.Thm_AvramDividend_Classical_avram_locmoll_band_frozen_reserve_bounds
import Theorems.hex_0e.hex_81.Thm_AvramDividend_Classical_avram_locmoll_band_generic_secant_envelope
import Theorems.hex_02.hex_cb.Thm_AvramDividend_Classical_avram_locmoll_band_grid_corrected_value_cost
import Theorems.hex_e3.hex_38.Thm_AvramDividend_Classical_avram_locmoll_band_secant_atom_product
import Theorems.hex_93.hex_91.Thm_AvramDividend_Classical_avram_locmoll_band_secant_atomic_integral
import Theorems.hex_47.hex_9c.Thm_AvramDividend_Classical_avram_locmoll_band_secant_cell_mass
import Theorems.hex_ed.hex_7c.Thm_AvramDividend_Classical_avram_locmoll_band_secant_dct
import Theorems.hex_63.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_band_secant_diffuse_integral
import Theorems.hex_e5.hex_18.Thm_AvramDividend_Classical_avram_locmoll_band_secant_integrable
import Theorems.hex_37.hex_de.Thm_AvramDividend_Classical_avram_locmoll_band_step_integral_with_initial
import Theorems.hex_c6.hex_1b.Thm_AvramDividend_Classical_avram_locmoll_band_step_pointwise_endpoints
import Theorems.hex_03.hex_d0.Thm_AvramDividend_Classical_avram_locmoll_band_step_witness_three
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_b5.hex_d9.Thm_AvramDividend_Classical_avram_locmoll_band_zero_drop_measurable
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
private theorem unsigned_atomic_residual_summable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    ∀ ω, Summable (J ω) := by 
  dsimp only
  intro ω
  obtain ⟨K, hK, hsec⟩ := avram_locmoll_band_compact_secant g hg R
  have hs := avram_locmoll_band_atomic_cash_summable X x q hq.le D hD.1.1 ω (θ ω)
  apply (hs.mul_left (1 + K)).of_norm_bounded
  intro s
  split
  next he =>
    have hb := avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω s he.1 he.2
    have hd := dividendStrategy_le_rightLimit D hD.1.1 ω s
    have hdiff := hsec (x + X.X s ω - rightLimit D s ω) hb.2 (riskProcess X x D s ω) hb.1
    rw [show x + X.X s ω - rightLimit D s ω - riskProcess X x D s ω =
      -(rightLimit D s ω - D s ω) by unfold riskProcess; ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hd)] at hdiff
    simp only [if_pos he, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht := abs_add_le (rightLimit D s ω - D s ω) (g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
    rw [abs_of_nonneg (sub_nonneg.mpr hd)] at ht
    rw [add_sub_assoc]
    calc
      _ ≤ Real.exp (-(q * (s : ℝ))) * ((1 + K) * (rightLimit D s ω - D s ω)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  next he => simp [he]

private theorem unsigned_physical_step_witness
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    ∀ ω, ∃ a b c : ℕ → ℝ → ℝ,
      (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n)) ∧
      (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = Real.exp (-(q * (r : ℝ))))) := by 
  dsimp only
  intro ω
  let v : ℕ → ℕ → ℝ≥0 := fun n i => min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
  let A : ℕ → ℕ → ℝ := fun n i => x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω
  let B : ℕ → ℕ → ℝ := fun n i =>
    let r := v n (i+1)
    if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
  let E : ℕ → ℕ → ℝ := fun n i => Real.exp (-(q * (v n (i+1) : ℝ)))
  obtain ⟨a,b,c,hmf,h0,hcell⟩ := avram_locmoll_band_step_witness_three
    (fun n i => (v n i : ℝ)) (fun n => m n + 1) (θ ω : ℝ)
    (avram_locmoll_band_clipped_grid_unique T.toNNReal (θ ω) (hθle ω) m)
    x (x - rightLimit D 0 ω) 1 A B E
  refine ⟨a,b,c,hmf,?_⟩
  intro n t ht
  refine ⟨?_,?_⟩
  · intro hz
    subst t
    exact h0 n
  · intro hp
    obtain ⟨i,hi,hv,ha,hb,hc⟩ := hcell n t ⟨hp,ht.2⟩
    exact ⟨i,Finset.mem_range.mp hi,hv.1,hv.2,ha,hb,hc⟩

private theorem unsigned_physical_step_bounds
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
    let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = Real.exp (-(q * (r : ℝ))))) →
    ∃ L : ℝ, (∀ᵐ t ∂μ, B t ≤ A t ∧ ∀ n, b n t ≤ a n t) ∧
      ∀ n, ∀ᵐ t ∂μ, a n t ∈ Icc (-L) L ∧ b n t ∈ Icc (-L) L ∧
        b n t ≤ a n t ∧ |c n t| ≤ 1 ∧ |E t| ≤ 1 := by 
  dsimp only
  intro hcell
  let S := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  obtain ⟨L,hL,hxL,hzero,hf,hpre⟩ :=
    avram_locmoll_band_frozen_reserve_bounds X x D hD.1.1 ω (θ ω)
  have hpoint : ∀ n t, t ∈ S → a n t ∈ Icc (-L) L ∧ b n t ∈ Icc (-L) L ∧
      b n t ≤ a n t ∧ |c n t| ≤ 1 ∧ |Real.exp (-(q * t))| ≤ 1 := by
    intro n t ht
    have hE : |Real.exp (-(q * t))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1.1])
    by_cases hz : t = 0
    · subst t
      obtain ⟨ha,hb,hc⟩ := (hcell n 0 ht).1 rfl
      rw [ha,hb,hc]
      have h := dividendStrategy_le_rightLimit D hD.1.1 ω 0
      rw [hD.1.1.1 ω] at h
      exact ⟨hxL,hzero,by linarith,by simp,hE⟩
    · have hp : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm hz)
      obtain ⟨i,hi,hl,hr,ha,hb,hc⟩ := (hcell n t ht).2 hp
      let l := min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
      let r := min (((i+1 : ℕ) : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
      have hlr : l < r := NNReal.coe_lt_coe.mp (hl.trans_le hr)
      have hlt : l ≤ θ ω := min_le_right _ _
      have hrt : r ≤ θ ω := min_le_right _ _
      rw [ha,hb,hc]
      change (x + X.X r ω - rightLimit D l ω) ∈ Icc (-L) L ∧ _ 
      refine ⟨hf l r hlt hrt,?_,?_,?_,hE⟩
      · split
        · exact hpre r hrt
        · exact hf r r hrt hrt
      · split
        · have h := avram_gledger87_original_strict_rightlimit_le_later_dividend D hD.1.1 ω l r hlr
          change x + X.X r ω - D r ω ≤ x + X.X r ω - rightLimit D l ω
          linarith
        · have h := avram_wave3_03_dividendStrategy_rightLimit_monotone D hD.1.1 ω hlr.le
          linarith
      · rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le r.2))
  refine ⟨L,?_,fun n => (ae_restrict_mem hS).mono (hpoint n)⟩
  filter_upwards [ae_restrict_mem hS] with t ht
  refine ⟨?_,fun n => (hpoint n t ht).2.2.1⟩
  have h := dividendStrategy_le_rightLimit D hD.1.1 ω t.toNNReal
  change x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω ≤ x + X.X t.toNNReal ω - D t.toNNReal ω
  linarith

private theorem unsigned_physical_step_envelope
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
    let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n)) →
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = Real.exp (-(q * (r : ℝ))))) →
    ∃ K : ℝ, (∀ᵐ t ∂μ, B t ≤ A t ∧ ∀ n, b n t ≤ a n t) ∧
      (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ => K) μ ∧
      (∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ K) := by 
  dsimp only
  intro hmF hcell
  obtain ⟨L,horder,hdom⟩ := unsigned_physical_step_bounds X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω a b c hcell
  let μ := (dividendMeasure D ω).restrict (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD.1.1 ω (θ ω)
  have hE : Measurable (fun t : ℝ => Real.exp (-(q * t))) := by fun_prop
  obtain ⟨K,hF,hK,hbound⟩ := avram_locmoll_band_generic_secant_envelope μ g hg a b c _ L hmF hE hdom
  exact ⟨K,horder,hF,hK,hbound⟩

private theorem unsigned_physical_step_cost_integral
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let Cost : ℕ → ℝ := fun n =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
      let B' : ℝ≥0 → ℝ := fun r =>
        if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
        then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
      (g x - g (x - rightLimit D 0 ω)) +
        ∑ i ∈ Finset.range (k n), if v i < v (i+1) then E (v (i+1) : ℝ) *
          (g (Z i) - g (B' (v (i+1)))) else 0
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = E (r : ℝ))) →
    ∀ n, (∫ t, c n t * Q (a n t) (b n t) ∂μ) = Cost n := by 
  classical
  dsimp only
  intro hcell n
  let S := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  let μ := (dividendMeasure D ω).restrict S
  let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
  let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
  let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
  let B : ℝ≥0 → ℝ := fun r =>
    if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
    then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
  let f : ℕ → ℝ := fun i => Real.exp (-(q * (v (i+1) : ℝ))) * Q (Z i) (B (v (i+1)))
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD.1.1 ω (θ ω)
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  obtain ⟨hmono,_,_⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  have hv : Monotone v := fun i j hij => min_le_min (hmono n hij) le_rfl
  have hpos := avram_locmoll_band_clipped_grid_unique T.toNNReal (θ ω) (hθle ω) m n
  have hsupp : ∀ᵐ t ∂μ, t ∈ Icc 0 (θ ω : ℝ) :=
    (ae_restrict_mem hS).mono (fun t ht => ⟨ht.1.1,ht.2⟩)
  obtain ⟨ha0,hb0,hc0⟩ := (hcell n 0 ⟨⟨le_rfl,Or.inl rfl⟩,(θ ω).2⟩).1 rfl
  let F : ℝ → ℝ := fun t => c n t * Q (a n t) (b n t)
  have hF0 : F 0 = Q x (x - rightLimit D 0 ω) := by simp [F,ha0,hb0,hc0]
  have hF : ∀ i ∈ Finset.range (m n+1), ∀ᵐ t ∂μ,
      t ∈ Ioc (v i : ℝ) (v (i+1) : ℝ) → F t = f i := by
    intro i hi
    filter_upwards [ae_restrict_mem hS] with t ht hvi
    have hp : 0 < t := lt_of_le_of_lt (v i).2 hvi.1
    obtain ⟨j,hj,hjv,hju⟩ := hpos t ⟨hp,ht.2⟩
    obtain ⟨l,hl,hll,hlr,ha,hb,hc⟩ := (hcell n t ht).2 hp
    have hil : i = l := (hju i hi hvi).trans (hju l (Finset.mem_range.mpr hl) ⟨hll,hlr⟩).symm
    subst l
    simp only [F,ha,hb,hc,f,Z,B,v]
  have heq := avram_locmoll_band_step_integral_with_initial μ
    (fun i => (v i : ℝ)) (m n+1) (θ ω : ℝ)
    (fun i j hij => NNReal.coe_le_coe.mpr (hv hij))
    (by simp [v]) hsupp hpos F _ f hF0 hF
  rw [heq,avram_locmoll_band_eligible_initial_mass X x D hD.1.1 ω (θ ω)]
  have hinit := avram_locmoll_band_secant_cell_mass g x (x - rightLimit D 0 ω)
  change Q x (x - rightLimit D 0 ω) * (x - (x - rightLimit D 0 ω)) = _ at hinit
  rw [show x - (x - rightLimit D 0 ω) = rightLimit D 0 ω by ring] at hinit
  rw [mul_comm (rightLimit D 0 ω),hinit]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact avram_locmoll_band_cell_cost_exact X x q D hD.1.1 ω (θ ω) g
    (v i) (v (i+1)) (hv (Nat.le_succ i)) (min_le_right _ _)
    (avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix ω)

private theorem unsigned_physical_dividend_cost_algebra
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let v : ℕ → ℕ → ℝ≥0 := fun n i =>
      min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
    let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
    let Z : ℕ → ℕ → ℝ := fun n i => x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω
    let S : ℕ → ℕ → ℝ := fun n i => (E (v n (i+1)) - E (v n i)) * g (Y (v n i)) +
      E (v n (i+1)) * (g (Z n i) - g (Y (v n i)))
    let L : ℕ → ℕ → ℝ := fun n i =>
      E (v n (i+1)) * (g (riskProcess X x D (v n (i+1)) ω) - g (Z n i))
    let R' : ℕ → ℕ → ℝ := fun n i =>
      E (v n (i+1)) * (g (Y (v n (i+1))) - g (riskProcess X x D (v n (i+1)) ω))
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else Y r
    let correction := if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E (θ ω) * (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))
    ∀ n, (g (x - rightLimit D 0 ω) - g x) +
      (∑ i ∈ Finset.range (m n+1), (S n i + L n i + R' n i)) + correction -
      (∑ i ∈ Finset.range (m n+1), S n i) =
      -(g x - g (x - rightLimit D 0 ω) + ∑ i ∈ Finset.range (m n+1),
        if v n i < v n (i+1) then E (v n (i+1)) * (g (Z n i) - g (B (v n (i+1)))) else 0) := by 
  dsimp only
  intro n
  let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
  let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
  let S : ℕ → ℝ := fun i => (E (v (i+1)) - E (v i)) * g (Y (v i)) +
    E (v (i+1)) * (g (Z i) - g (Y (v i)))
  let L : ℕ → ℝ := fun i => E (v (i+1)) * (g (riskProcess X x D (v (i+1)) ω) - g (Z i))
  let R' : ℕ → ℝ := fun i => E (v (i+1)) * (g (Y (v (i+1))) - g (riskProcess X x D (v (i+1)) ω))
  let W : ℕ → ℝ := fun i => E (v (i+1)) * (g (Z i) - g (Y (v (i+1))))
  obtain ⟨hmono,_,hend⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  have hv : Monotone v := fun i j hij => min_le_min (hmono n hij) le_rfl
  have h0 : v 0 = 0 := by simp [v]
  have hN : v (m n+1) = θ ω := by
    have he : ((m n+1 : ℕ) : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0)+1) = T.toNNReal := hend n
    change min (((m n+1 : ℕ) : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0)+1)) (θ ω) = θ ω
    rw [he,min_eq_right (hθle ω)]
  have hCost := avram_locmoll_band_grid_corrected_value_cost X x q D hD.1.1 ω (θ ω) g
    v (m n+1) hv h0 hN
  dsimp only at hCost
  have hsum : (∑ i ∈ Finset.range (m n+1), (S i + L i + R' i)) =
      (∑ i ∈ Finset.range (m n+1), S i) - ∑ i ∈ Finset.range (m n+1), W i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [L,R',W]
    ring
  change (g (x - rightLimit D 0 ω) - g x) +
    (∑ i ∈ Finset.range (m n+1), (S i + L i + R' i)) +
    (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E (θ ω) * (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
    (∑ i ∈ Finset.range (m n+1), S i) = _
  rw [hsum]
  change _ = -(g x - g (x - rightLimit D 0 ω) + _)
  rw [hCost]
  change _ = -(g x - g (x - rightLimit D 0 ω) + ((∑ i ∈ Finset.range (m n+1), W i) -
    (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then 0 else
      E (θ ω) * (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω))))))
  ring

private theorem unsigned_physical_step_ledger
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    let Dividend : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      let pre : Prop := θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      (g (x - rightLimit D 0 ω) - g x) +
        (∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
            E (v (i + 1)) * (g (Z i) - g (Y (v i))) +
            E (v (i + 1)) *
              (g (riskProcess X x D (v (i + 1)) ω) - g (Z i)) +
            E (v (i + 1)) *
              (g (Y (v (i + 1))) -
                g (riskProcess X x D (v (i + 1)) ω)))) +
        (if pre then 0 else E (θ ω) *
          (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
        Source n ω
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
    let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n)) →
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = E (r : ℝ))) →
    (∀ n, Integrable (F n) μ) →
    ∀ n, Dividend n ω + Cash ω = ∫ t, F n t ∂μ := by 
  dsimp only
  intro hmeas hcell hInt n
  obtain ⟨hE,hCash⟩ := avram_locmoll_band_cash_real_discount_integral X x q hq.le D hD.1.1 ω (θ ω)
  have hCost := unsigned_physical_step_cost_integral X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω a b c hcell n
  have hDiv := unsigned_physical_dividend_cost_algebra X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω a b c n
  have hSub := integral_sub hE (hInt n)
  have hEq : (fun t => Real.exp (-(q * t)) -
      (Real.exp (-(q * t)) - c n t * (if a n t = b n t then deriv g (a n t) else
        (g (a n t) - g (b n t)) / (a n t - b n t)))) =
      (fun t => c n t * (if a n t = b n t then deriv g (a n t) else
        (g (a n t) - g (b n t)) / (a n t - b n t))) := by
    funext t
    ring
  rw [hEq,hCash,hCost] at hSub
  linarith

private theorem unsigned_dividend_step_without_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    let Dividend : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      let pre : Prop := θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      (g (x - rightLimit D 0 ω) - g x) +
        (∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
            E (v (i + 1)) * (g (Z i) - g (Y (v i))) +
            E (v (i + 1)) *
              (g (riskProcess X x D (v (i + 1)) ω) - g (Z i)) +
            E (v (i + 1)) *
              (g (Y (v (i + 1))) -
                g (riskProcess X x D (v (i + 1)) ω)))) +
        (if pre then 0 else E (θ ω) *
          (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
        Source n ω
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    ∀ ω, ∃ (a b c : ℕ → ℝ → ℝ) (K : ℝ),
      let μ := (dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
      let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
      let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
      let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
      let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
      (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = E (r : ℝ))) ∧
      (∀ᵐ t ∂μ, B t ≤ A t ∧ ∀ n, b n t ≤ a n t) ∧
      (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ => K) μ ∧
      (∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ K) ∧
      (∀ n, Dividend n ω + Cash ω = ∫ t, F n t ∂μ) := by 
  dsimp only
  intro ω
  obtain ⟨a,b,c,hmeas,hcell⟩ := unsigned_physical_step_witness X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω
  obtain ⟨K,horder,hF,hK,hbound⟩ :=
    unsigned_physical_step_envelope X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω a b c hmeas hcell
  have hInt := fun n => hK.mono' (hF n) (hbound n)
  exact ⟨a,b,c,K,hcell,horder,hF,hK,hbound,
    unsigned_physical_step_ledger X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω a b c hmeas hcell hInt⟩

private theorem unsigned_dividend_step_certificate
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    let Dividend : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      let pre : Prop := θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      (g (x - rightLimit D 0 ω) - g x) +
        (∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
            E (v (i + 1)) * (g (Z i) - g (Y (v i))) +
            E (v (i + 1)) *
              (g (riskProcess X x D (v (i + 1)) ω) - g (Z i)) +
            E (v (i + 1)) *
              (g (Y (v (i + 1))) -
                g (riskProcess X x D (v (i + 1)) ω)))) +
        (if pre then 0 else E (θ ω) *
          (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
        Source n ω
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    ∀ ω, ∃ (a b c : ℕ → ℝ → ℝ) (K : ℝ),
      let μ := (dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
      let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
      let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
      let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
      let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
      (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = E (r : ℝ))) ∧
      (∀ᵐ t ∂μ, B t ≤ A t ∧ ∀ n, b n t ≤ a n t) ∧
      (∀ᵐ t ∂μ, Tendsto (fun n => a n t) atTop (𝓝 (A t)) ∧
        Tendsto (fun n => b n t) atTop (𝓝 (B t)) ∧
        Tendsto (fun n => c n t) atTop (𝓝 (E t))) ∧
      (∀ n, AEStronglyMeasurable (F n) μ) ∧
      Integrable (fun _ : ℝ => K) μ ∧
      (∀ n, ∀ᵐ t ∂μ, ‖F n t‖ ≤ K) ∧
      (∀ n, Dividend n ω + Cash ω = ∫ t, F n t ∂μ) := by 
  dsimp only
  intro ω
  obtain ⟨a,b,c,K,hs,ho,hF,hK,hbound,hgrid⟩ :=
    unsigned_dividend_step_without_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω
  refine ⟨a,b,c,K,hs,ho,?_,hF,hK,hbound,hgrid⟩
  have hmeas : MeasurableSet (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)) :=
    (avram_p4_d_dividend_original_paymentTimes_measurableSet (ruinTime X x D ω)).inter measurableSet_Iic
  filter_upwards [ae_restrict_mem hmeas] with t ht
  have he := ht.1
  change 0 ≤ t ∧ (t = 0 ∨ ENNReal.ofReal t < ruinTime X x D ω) at he
  exact avram_locmoll_band_step_pointwise_endpoints X x q D hD.1.1 ω T.toNNReal (θ ω)
    m hm a b c t he.1 ht.2 he.2 (fun n => (hs n t ht).1) (fun n => (hs n t ht).2)

private theorem unsigned_dividend_secant_integral_exact
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    ∀ ω,
      let μ := (dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
      (∫ t, Real.exp (-(q * t)) *
        (1 - Q (riskProcess X x D t.toNNReal ω)
          (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω)) ∂μ) =
        Diff ω + ∑' s : ℝ≥0, J ω s := by 
  dsimp only
  intro ω
  let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
  let μ := (dividendMeasure D ω).restrict S
  have hU : MeasurableSet U := avram_locmoll_band_zero_drop_measurable D hD.1.1 ω
  have hf := avram_locmoll_band_secant_integrable X x q D hD.1.1 ω (θ ω)
    g hg R hq.le (avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω)
  have hsplit := integral_add_compl hU hf
  have hdiff := avram_locmoll_band_secant_diffuse_integral X x q D hD.1.1 ω (θ ω) g
  have hatom := avram_locmoll_band_secant_atomic_integral X x q D hD.1.1 ω (θ ω) g hg hf
    (avram_locmoll_band_secant_atom_product X x q D hD.1.1 ω (θ ω) g)
  rw [← hsplit, hdiff, hatom]

private theorem unsigned_dividend_grid_limit_only
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    let Dividend : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      let pre : Prop := θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      (g (x - rightLimit D 0 ω) - g x) +
        (∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
            E (v (i + 1)) * (g (Z i) - g (Y (v i))) +
            E (v (i + 1)) *
              (g (riskProcess X x D (v (i + 1)) ω) - g (Z i)) +
            E (v (i + 1)) *
              (g (Y (v (i + 1))) -
                g (riskProcess X x D (v (i + 1)) ω)))) +
        (if pre then 0 else E (θ ω) *
          (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
        Source n ω
    ∀ᵐ ω ∂P, Tendsto (fun n => Dividend n ω + Cash ω) atTop
      (𝓝 (Diff ω + ∑' s : ℝ≥0, J ω s)) := by 
  dsimp only
  apply Filter.Eventually.of_forall
  intro ω
  obtain ⟨a,b,c,K,_,ho,he,hmF,hK,hbound,hgrid⟩ :=
    unsigned_dividend_step_certificate X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω
  have ht := avram_locmoll_band_secant_dct _ g hg a b c _ _ _ K ho he hmF hK hbound
  rw [unsigned_dividend_secant_integral_exact X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm ω] at ht
  exact ht.congr' (Filter.Eventually.of_forall (fun n => (hgrid n).symm))

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    let Dividend : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      let pre : Prop := θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      (g (x - rightLimit D 0 ω) - g x) +
        (∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
            E (v (i + 1)) * (g (Z i) - g (Y (v i))) +
            E (v (i + 1)) *
              (g (riskProcess X x D (v (i + 1)) ω) - g (Z i)) +
            E (v (i + 1)) *
              (g (Y (v (i + 1))) -
                g (riskProcess X x D (v (i + 1)) ω)))) +
        (if pre then 0 else E (θ ω) *
          (g (riskProcess X x D (θ ω) ω) - g (Y (θ ω)))) -
        Source n ω
    ∀ᵐ ω ∂P, Summable (J ω) ∧
      Tendsto (fun n => Dividend n ω + Cash ω) atTop (𝓝 (Diff ω + ∑' s : ℝ≥0, J ω s)) := by 
  dsimp only
  have hs := unsigned_atomic_residual_summable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hl := unsigned_dividend_grid_limit_only X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm
  filter_upwards [hl] with ω hw
  exact ⟨hs ω, hw⟩
