-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.discrete_maximal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:19:31.216193+00:00
-- url     : https://prove2.me/submissions/954e976b-8525-4e0d-b694-d00a8d383e7e

import Theorems.hex_33.hex_ef.Thm_PeskirShiryaev_SharpInequalities_verification_function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Martingale.Basic
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace DBAux
open PeskirShiryaev.SharpInequalities

lemma log_le_div_e {z : ℝ} (hz : 0 < z) : Real.log z ≤ z / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < z / Real.exp 1 by positivity)
  rw [Real.log_div hz.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma mul_log_ge (y : ℝ) (hy : 0 ≤ y) : -(1 / Real.exp 1) ≤ y * Real.log y := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp; positivity
  · have := log_le_div_e (inv_pos.mpr h)
    rw [Real.log_inv] at this
    have e : y * (y⁻¹ / Real.exp 1) = 1 / Real.exp 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left this h.le]

lemma cost_ge (k : LogCost) (y : ℝ) (hy : 0 ≤ y) : -(1 / Real.exp 1) ≤ logarithmicCost k y := by
  cases k
  · exact mul_log_ge y hy
  · simp only [logarithmicCost]
    have : 0 ≤ y * max (Real.log y) 0 := mul_nonneg hy (le_max_right _ _)
    have : 0 < 1 / Real.exp 1 := by positivity
    linarith

noncomputable def Gp (y : ℝ) : ℝ := y * max (Real.log y) 0

lemma Gp_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Gp y := mul_nonneg hy (le_max_right _ _)

lemma Gp_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Gp a ≤ Gp b := by
  unfold Gp
  rcases ha.eq_or_lt with h | h
  · subst h; simp; exact mul_nonneg (ha.trans hab) (le_max_right _ _)
  · exact mul_le_mul hab (max_le_max (Real.log_le_log h hab) le_rfl) (le_max_right _ _)
      (ha.trans hab)

lemma Gp_le_abs_cost (k : LogCost) {y : ℝ} (hy : 0 ≤ y) : Gp y ≤ |logarithmicCost k y| := by
  cases k
  · simp only [logarithmicCost, Gp]
    rw [mul_max_of_nonneg _ _ hy, mul_zero]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · simp only [logarithmicCost, Gp]; exact le_abs_self _

lemma Gp_measurable : Measurable Gp := by
  unfold Gp; fun_prop

lemma cost_measurable (k : LogCost) : Measurable (logarithmicCost k) := by
  cases k
  · show Measurable fun y : ℝ => y * Real.log y
    fun_prop
  · show Measurable fun y : ℝ => y * max (Real.log y) 0
    fun_prop

lemma young (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * max (Real.log b) 0 ≤ Gp a + b / Real.exp 1 := by
  have hb' : 0 ≤ b / Real.exp 1 := by positivity
  have hGa := Gp_nonneg ha
  rcases le_or_gt (Real.log b) 0 with h | h
  · rw [max_eq_right h, mul_zero]; linarith
  · rw [max_eq_left h.le]
    rcases ha.eq_or_lt with h0 | h0
    · subst h0; simp; linarith
    have hbpos : 0 < b := by
      by_contra hh; push Not at hh
      have : b = 0 := le_antisymm hh hb
      rw [this, Real.log_zero] at h; exact lt_irrefl _ h
    have key := log_le_div_e (div_pos hbpos h0)
    rw [Real.log_div hbpos.ne' h0.ne'] at key
    have e1 : a * (b / a / Real.exp 1) = b / Real.exp 1 := by field_simp
    have : a * Real.log b ≤ a * Real.log a + b / Real.exp 1 := by
      nlinarith [mul_le_mul_of_nonneg_left key h0.le]
    have : a * Real.log a ≤ Gp a := by
      unfold Gp; exact mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    linarith

noncomputable def gq (q : ℝ) : ℝ := if 1 ≤ q then 1 + Real.log q else 0

lemma gq_nonneg (q : ℝ) : 0 ≤ gq q := by
  unfold gq; split_ifs with h
  · have := Real.log_nonneg h; linarith
  · exact le_rfl

lemma gq_le (q M : ℝ) (hM : 1 ≤ M) (hq : q ≤ M) : gq q ≤ 1 + Real.log M := by
  unfold gq; split_ifs with h
  · have := Real.log_le_log (by linarith) hq; linarith
  · have := Real.log_nonneg hM; linarith

lemma gq_measurable : Measurable gq := by
  unfold gq; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma tangent (q y : ℝ) (hq : 0 ≤ q) (hy : 0 ≤ y) : Gp q + gq q * (y - q) ≤ Gp y := by
  unfold gq Gp
  split_ifs with h1
  · have hq0 : 0 < q := by linarith
    rw [max_eq_left (Real.log_nonneg h1)]
    rcases le_or_gt 1 y with hy1 | hy1
    · have hy0 : 0 < y := by linarith
      rw [max_eq_left (Real.log_nonneg hy1)]
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hq0)
      rw [Real.log_div hy0.ne' hq0.ne', inv_div] at this
      have e : y * (1 - q / y) = y - q := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left this hy0.le]
    · rw [max_eq_right (Real.log_nonpos hy hy1.le), mul_zero]
      have h2 := Real.log_le_sub_one_of_pos hq0
      have h3 := Real.log_nonneg h1
      nlinarith
  · push Not at h1
    rw [max_eq_right (Real.log_nonpos hq h1.le), mul_zero, zero_mul, add_zero]
    exact mul_nonneg hy (le_max_right _ _)

def rm (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | k+1 => max (rm y k) (y (k+1))

lemma rm_ge (y : ℕ → ℝ) : ∀ k j, j ≤ k → y j ≤ rm y k
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this; exact le_rfl
  | k+1, j, hj => by
    rcases Nat.lt_or_ge j (k+1) with h | h
    · exact (rm_ge y k j (by omega)).trans (le_max_left _ _)
    · have : j = k + 1 := by omega
      subst this; exact le_max_right _ _

lemma rm_exists (y : ℕ → ℝ) : ∀ k, ∃ j ≤ k, rm y k = y j
  | 0 => ⟨0, le_rfl, rfl⟩
  | k+1 => by
    obtain ⟨j, hj, e⟩ := rm_exists y k
    show ∃ j ≤ k + 1, max (rm y k) (y (k+1)) = y j
    rcases le_total (rm y k) (y (k+1)) with h | h
    · exact ⟨k+1, le_rfl, max_eq_right h⟩
    · exact ⟨j, by omega, by rw [max_eq_left h, e]⟩

lemma pathwise (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (W x : ℝ)
    (hLaff : ∀ y y' s, L y' s = L y s + h s * (y' - y))
    (hjump : ∀ s y, 0 ≤ s → s ≤ y → L y y ≤ L y s)
    (hdiag : L x x = W)
    (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) (h0 : y 0 = x) :
    ∀ m, L (y m) (rm y m) ≤ W + ∑ k ∈ Finset.range m, h (rm y k) * (y (k+1) - y k)
  | 0 => by simp [rm, h0, hdiag]
  | m+1 => by
    have ih := pathwise L h W x hLaff hjump hdiag y hy h0 m
    rw [Finset.sum_range_succ]
    have h1 : L (y (m+1)) (rm y (m+1)) ≤ L (y (m+1)) (rm y m) := by
      show L (y (m+1)) (max (rm y m) (y (m+1))) ≤ _
      rcases le_total (rm y m) (y (m+1)) with hh | hh
      · rw [max_eq_right hh]
        exact hjump _ _ ((hy 0).trans (rm_ge y m 0 (Nat.zero_le _))) hh
      · rw [max_eq_left hh]
    have h2 := hLaff (y m) (y (m+1)) (rm y m)
    linarith

section Prob
set_option linter.unusedSectionVars false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}

lemma lemA (hY : Submartingale Y 𝒢 P) {j m : ℕ} (hjm : j ≤ m) {Z : Ω → ℝ}
    (hZm : StronglyMeasurable[𝒢 j] Z) (hZ0 : 0 ≤ᵐ[P] Z)
    (hi1 : Integrable (fun ω => Z ω * Y j ω) P) (hi2 : Integrable (fun ω => Z ω * Y m ω) P) :
    ∫ ω, Z ω * Y j ω ∂P ≤ ∫ ω, Z ω * Y m ω ∂P := by
  have h1 : P[Z * Y m | 𝒢 j] =ᵐ[P] Z * P[Y m | 𝒢 j] :=
    condExp_mul_of_stronglyMeasurable_left hZm hi2 (hY.integrable m)
  have hint : Integrable (Z * P[Y m | 𝒢 j]) P := (integrable_condExp).congr h1
  calc ∫ ω, Z ω * Y j ω ∂P ≤ ∫ ω, (Z * P[Y m | 𝒢 j]) ω ∂P := by
        apply integral_mono_ae hi1 hint
        filter_upwards [hY.ae_le_condExp hjm, hZ0] with ω h1 h2
        simp only [Pi.mul_apply]
        exact mul_le_mul_of_nonneg_left h1 h2
    _ = ∫ ω, P[Z * Y m | 𝒢 j] ω ∂P := (integral_congr_ae h1).symm
    _ = ∫ ω, Z ω * Y m ω ∂P := integral_condExp (𝒢.le j)

lemma meas_le (hY : Submartingale Y 𝒢 P) {j k : ℕ} (hjk : j ≤ k) : Measurable[𝒢 k] (Y j) :=
  ((hY.1 j).mono (𝒢.mono hjk)).measurable

lemma rm_meas (hY : Submartingale Y 𝒢 P) : ∀ k, Measurable[𝒢 k] (fun ω => rm (fun j => Y j ω) k)
  | 0 => meas_le hY le_rfl
  | k+1 => by
    have ih := rm_meas hY k
    show Measurable[𝒢 (k+1)] (fun ω => max (rm (fun j => Y j ω) k) (Y (k+1) ω))
    exact Measurable.max (ih.mono (𝒢.mono (Nat.le_succ k)) le_rfl) (meas_le hY le_rfl)

lemma rm_meas' (hY : Submartingale Y 𝒢 P) (k : ℕ) : Measurable (fun ω => rm (fun j => Y j ω) k) :=
  (rm_meas hY k).mono (𝒢.le k) le_rfl

lemma rm_int (hY : Submartingale Y 𝒢 P) : ∀ k, Integrable (fun ω => rm (fun j => Y j ω) k) P
  | 0 => hY.integrable 0
  | k+1 => by
    show Integrable (fun ω => max (rm (fun j => Y j ω) k) (Y (k+1) ω)) P
    exact (rm_int hY k).sup (hY.integrable (k+1))

lemma int_hmul {h : ℝ → ℝ} (hh : Measurable h) {A : ℝ}
    (hA : ∀ s, 0 ≤ s → -h s ≤ A * (1 + max (Real.log s) 0)) (hh0 : ∀ s, h s ≤ 0)
    {S V : Ω → ℝ} (hSm : Measurable S) (hS0 : 0 ≤ᵐ[P] S) (hV0 : 0 ≤ᵐ[P] V)
    (hSi : Integrable S P) (hVi : Integrable V P) (hGi : Integrable (fun ω => Gp (V ω)) P) :
    Integrable (fun ω => h (S ω) * V ω) P := by
  have hA0 : 0 ≤ A := by
    have := hA 1 zero_le_one; have := hh0 1; simp at *; linarith
  refine Integrable.mono' (((hVi.const_mul A).add ((hGi.add (hSi.div_const (Real.exp 1))).const_mul A)))
    ((hh.comp hSm).aestronglyMeasurable.mul hVi.aestronglyMeasurable) ?_
  filter_upwards [hS0, hV0] with ω hs hv
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (hh0 _), abs_of_nonneg hv]
  have h1 := hA (S ω) hs
  have h2 := young (V ω) (S ω) hv hs
  have h3 : -h (S ω) * V ω ≤ A * (1 + max (Real.log (S ω)) 0) * V ω :=
    mul_le_mul_of_nonneg_right h1 hv
  have h4 : A * (V ω * max (Real.log (S ω)) 0) ≤ A * (Gp (V ω) + S ω / Real.exp 1) :=
    mul_le_mul_of_nonneg_left h2 hA0
  simp only [Pi.add_apply]
  nlinarith

lemma gp_int (hY : Submartingale Y 𝒢 P) (hnn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Y n ω) {j n : ℕ} (hjn : j ≤ n)
    (hn : Integrable (fun ω => Gp (Y n ω)) P) : Integrable (fun ω => Gp (Y j ω)) P := by
  set q : ℕ → Ω → ℝ := fun M ω => min (max (Y j ω) 0) ((M : ℝ) + 1) with hq
  have hqm : ∀ M, Measurable[𝒢 j] (q M) := fun M =>
    ((meas_le hY le_rfl).max measurable_const).min measurable_const
  have hqm' : ∀ M, Measurable (q M) := fun M => (hqm M).mono (𝒢.le j) le_rfl
  have hq0 : ∀ M ω, 0 ≤ q M ω := fun M ω => le_min (le_max_right _ _) (by positivity)
  have hqM : ∀ M ω, q M ω ≤ (M : ℝ) + 1 := fun M ω => min_le_right _ _
  have hqY : ∀ M, ∀ᵐ ω ∂P, q M ω ≤ Y j ω := fun M => by
    filter_upwards [hnn j] with ω hω
    exact (min_le_left _ _).trans (max_le le_rfl hω)
  have hbound : ∀ M, ∫ ω, Gp (q M ω) ∂P ≤ ∫ ω, Gp (Y n ω) ∂P := by
    intro M
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith
    set B := 1 + Real.log ((M : ℝ) + 1)
    have hgq : ∀ ω, 0 ≤ gq (q M ω) ∧ gq (q M ω) ≤ B := fun ω =>
      ⟨gq_nonneg _, gq_le _ _ hM1 (hqM M ω)⟩
    have hZm : StronglyMeasurable[𝒢 j] (fun ω => gq (q M ω)) :=
      (gq_measurable.comp (hqm M)).stronglyMeasurable
    have hZm' : Measurable (fun ω => gq (q M ω)) := gq_measurable.comp (hqm' M)
    have intZ : ∀ m, Integrable (fun ω => gq (q M ω) * Y m ω) P := fun m =>
      Integrable.mono' ((hY.integrable m).norm.const_mul B)
        (hZm'.aestronglyMeasurable.mul (hY.integrable m).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [norm_mul, Real.norm_eq_abs (gq _), abs_of_nonneg (hgq ω).1]
          exact mul_le_mul_of_nonneg_right (hgq ω).2 (norm_nonneg _))
    have hGq : Integrable (fun ω => Gp (q M ω)) P :=
      Integrable.of_bound (Gp_measurable.comp (hqm' M)).aestronglyMeasurable (Gp ((M:ℝ)+1))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Gp_nonneg (hq0 M ω))]
          exact Gp_mono (hq0 M ω) (hqM M ω))
    have hZq : Integrable (fun ω => gq (q M ω) * q M ω) P :=
      Integrable.of_bound (hZm'.mul (hqm' M)).aestronglyMeasurable (B * ((M:ℝ)+1))
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgq ω).1 (hq0 M ω))]
          exact mul_le_mul (hgq ω).2 (hqM M ω) (hq0 M ω) ((hgq ω).1.trans (hgq ω).2))
    have h1 := lemA hY hjn hZm (Eventually.of_forall fun ω => (hgq ω).1)
      (intZ j) (intZ n)
    have h2 : ∫ ω, gq (q M ω) * q M ω ∂P ≤ ∫ ω, gq (q M ω) * Y j ω ∂P := by
      apply integral_mono_ae hZq (intZ j)
      filter_upwards [hqY M] with ω hω
      exact mul_le_mul_of_nonneg_left hω (hgq ω).1
    have i1 : Integrable (fun ω => Gp (Y n ω) - gq (q M ω) * Y n ω) P := hn.sub (intZ n)
    have h3 : ∫ ω, Gp (q M ω) ∂P ≤
        ∫ ω, (Gp (Y n ω) - gq (q M ω) * Y n ω + gq (q M ω) * q M ω) ∂P := by
      apply integral_mono_ae hGq (i1.add hZq)
      filter_upwards [hnn n] with ω hω
      have := tangent (q M ω) (Y n ω) (hq0 M ω) hω
      simp only [Pi.add_apply]
      linarith
    rw [integral_add i1 hZq, integral_sub hn (intZ n)] at h3
    linarith
  have hnnj : 0 ≤ᵐ[P] fun ω => Gp (Y j ω) := by
    filter_upwards [hnn j] with ω hω using Gp_nonneg hω
  refine ⟨(Gp_measurable.comp ((meas_le hY le_rfl).mono (𝒢.le j) le_rfl)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnnj]
  have heq : (fun ω => ENNReal.ofReal (Gp (Y j ω))) =ᵐ[P]
      fun ω => ⨆ M : ℕ, ENNReal.ofReal (Gp (q M ω)) := by
    filter_upwards [hnn j] with ω hω
    apply le_antisymm
    · apply le_iSup_of_le (⌈Y j ω⌉₊)
      have : q (⌈Y j ω⌉₊) ω = Y j ω := by
        simp only [hq, max_eq_left hω]
        apply min_eq_left
        have := Nat.le_ceil (Y j ω); linarith
      rw [this]
    · exact iSup_le fun M => ENNReal.ofReal_le_ofReal
        (Gp_mono (hq0 M ω) ((min_le_left _ _).trans (max_le le_rfl hω)))
  rw [lintegral_congr_ae heq, lintegral_iSup]
  · refine lt_of_le_of_lt (iSup_le fun M => ?_)
      (ENNReal.ofReal_lt_top (r := ∫ ω, Gp (Y n ω) ∂P))
    · exact (ENNReal.ofReal_le_ofReal (hbound M)).trans' (by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact Integrable.of_bound (Gp_measurable.comp (hqm' M)).aestronglyMeasurable
            (Gp ((M:ℝ)+1)) (Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (Gp_nonneg (hq0 M ω))]
              exact Gp_mono (hq0 M ω) (hqM M ω))
        · exact Eventually.of_forall fun ω => Gp_nonneg (hq0 M ω))
  · exact fun M => ENNReal.measurable_ofReal.comp (Gp_measurable.comp (hqm' M))
  · intro M M' hMM' ω
    apply ENNReal.ofReal_le_ofReal
    apply Gp_mono (hq0 M ω)
    simp only [hq]
    apply min_le_min le_rfl
    have : (M : ℝ) ≤ M' := Nat.cast_le.mpr hMM'
    linarith

end Prob
end DBAux

open PeskirShiryaev.SharpInequalities DBAux in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (hY : Submartingale Y 𝒢 P) (x : ℝ) (hx : 0 ≤ x)
    (h0 : ∀ᵐ ω ∂P, Y 0 ω = x) (hnn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Y n ω)
    (k : LogCost) (c : ℝ) (hc : 1 < c) (n : ℕ) :
    ((∫⁻ ω, ⨆ j, ⨆ (_ : j ≤ n), ENNReal.ofReal (Y j ω) ∂P : ℝ≥0∞) : EReal) ≤
      (boundConstant k x c : EReal) + (c : EReal) * costExpectation P k (Y n) := by
  obtain ⟨L, h, A, hhm, hh0, hA, hLaff, hmaj, hjump, hdiag⟩ := verification_function k c hc
  have hc0 : (0 : ℝ) < c := by linarith
  set W := boundConstant k x c with hW
  have hF0 : 0 ≤ᵐ[P] fun ω => logarithmicCost k (Y n ω) + 1 / Real.exp 1 := by
    filter_upwards [hnn n] with ω hω
    have := cost_ge k (Y n ω) hω
    simp only [Pi.zero_apply]; linarith
  have hFm : Measurable fun ω => logarithmicCost k (Y n ω) + 1 / Real.exp 1 :=
    ((cost_measurable k).comp ((meas_le hY le_rfl).mono (𝒢.le n) le_rfl)).add measurable_const
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (logarithmicCost k (Y n ω) + 1 / Real.exp 1) ∂P = ⊤
  · have : costExpectation P k (Y n) = ⊤ := by
      unfold costExpectation; rw [htop]; simp
    rw [this, EReal.mul_top_of_pos (by exact_mod_cast hc0)]
    simp

  have hFi : Integrable (fun ω => logarithmicCost k (Y n ω) + 1 / Real.exp 1) P := by
    have := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hFm).aemeasurable htop
    refine this.congr ?_
    filter_upwards [hF0] with ω hω
    exact ENNReal.toReal_ofReal hω
  have hGi : Integrable (fun ω => logarithmicCost k (Y n ω)) P := by
    exact (hFi.sub (integrable_const (1 / Real.exp 1))).congr
      (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
  have hcost : costExpectation P k (Y n) = ((∫ ω, logarithmicCost k (Y n ω) ∂P : ℝ) : EReal) := by
    unfold costExpectation
    rw [← ofReal_integral_eq_lintegral_ofReal hFi hF0, EReal.coe_ennreal_ofReal,
      integral_add hGi (integrable_const _)]
    have hpos : 0 ≤ ∫ ω, logarithmicCost k (Y n ω) ∂P + ∫ ω, 1 / Real.exp 1 ∂P := by
      rw [← integral_add hGi (integrable_const _)]; exact integral_nonneg_of_ae hF0
    rw [max_eq_left hpos]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← EReal.coe_sub]; congr 1; ring

  have hGpn : Integrable (fun ω => Gp (Y n ω)) P := by
    refine Integrable.mono' hGi.abs (Gp_measurable.comp
      ((meas_le hY le_rfl).mono (𝒢.le n) le_rfl)).aestronglyMeasurable ?_
    filter_upwards [hnn n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Gp_nonneg hω)]
    exact Gp_le_abs_cost k hω
  have hGp : ∀ j ≤ n, Integrable (fun ω => Gp (Y j ω)) P := fun j hj => gp_int hY hnn hj hGpn
  set S : ℕ → Ω → ℝ := fun k ω => rm (fun j => Y j ω) k with hS
  have hall : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y j ω := ae_all_iff.mpr hnn
  have hS0 : ∀ k, 0 ≤ᵐ[P] S k := fun k => by
    filter_upwards [hall] with ω hω
    exact (hω 0).trans (rm_ge (fun j => Y j ω) k 0 (Nat.zero_le _))
  have hint : ∀ m, m < n → ∀ i, (i = m ∨ i = m + 1) →
      Integrable (fun ω => h (S m ω) * Y i ω) P := by
    intro m hm i hi
    have hin : i ≤ n := by omega
    exact int_hmul hhm hA hh0 (rm_meas' hY m) (hS0 m) (hnn i) (rm_int hY m) (hY.integrable i)
      (hGp i hin)

  have hpath : ∀ᵐ ω ∂P, S n ω ≤ W + c * logarithmicCost k (Y n ω) +
      ∑ m ∈ Finset.range n, (h (S m ω) * Y (m+1) ω - h (S m ω) * Y m ω) := by
    filter_upwards [hall, h0] with ω hω h0ω
    have h1 := pathwise L h W x hLaff hjump (hdiag x hx) (fun j => Y j ω) hω h0ω n
    have h2 := hmaj (Y n ω) (S n ω) (hω n) (rm_ge (fun j => Y j ω) n n le_rfl)
    have e : ∑ m ∈ Finset.range n, (h (S m ω) * Y (m+1) ω - h (S m ω) * Y m ω) =
        ∑ m ∈ Finset.range n, h (rm (fun j => Y j ω) m) * (Y (m+1) ω - Y m ω) := by
      apply Finset.sum_congr rfl; intro m _; simp only [hS]; ring
    rw [e]; simp only [hS] at h2 ⊢; linarith
  have hsumi : ∀ m ∈ Finset.range n,
      Integrable (fun ω => h (S m ω) * Y (m+1) ω - h (S m ω) * Y m ω) P := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    exact (hint m hm' (m+1) (Or.inr rfl)).sub (hint m hm' m (Or.inl rfl))
  have iA : Integrable (fun ω => W + c * logarithmicCost k (Y n ω)) P :=
    (integrable_const W).add (hGi.const_mul c)
  have iB : Integrable (fun ω => ∑ m ∈ Finset.range n,
      (h (S m ω) * Y (m+1) ω - h (S m ω) * Y m ω)) P := integrable_finsetSum _ hsumi
  have hRi : Integrable (fun ω => W + c * logarithmicCost k (Y n ω) +
      ∑ m ∈ Finset.range n, (h (S m ω) * Y (m+1) ω - h (S m ω) * Y m ω)) P := iA.add iB
  have hkey := integral_mono_ae (rm_int hY n) hRi hpath
  rw [integral_add iA iB,
    integral_add (integrable_const W) (hGi.const_mul c), integral_finsetSum _ hsumi,
    integral_const_mul] at hkey
  have hterm : ∀ m ∈ Finset.range n,
      ∫ ω, (h (S m ω) * Y (m+1) ω - h (S m ω) * Y m ω) ∂P ≤ 0 := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    have i1 := hint m hm' (m+1) (Or.inr rfl)
    have i0 := hint m hm' m (Or.inl rfl)
    rw [integral_sub i1 i0]
    have := lemA hY (Nat.le_succ m) (Z := fun ω => -h (S m ω))
      ((hhm.comp (rm_meas hY m)).neg.stronglyMeasurable)
      (Eventually.of_forall fun ω => by simp only [Pi.zero_apply]; linarith [hh0 (S m ω)])
      (by simpa [neg_mul] using i0.neg) (by simpa [neg_mul] using i1.neg)
    simp only [neg_mul, integral_neg] at this
    linarith
  have hsum := Finset.sum_nonpos hterm
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hkey
  have hfin : ∫ ω, S n ω ∂P ≤ W + c * ∫ ω, logarithmicCost k (Y n ω) ∂P := by linarith

  have hlhs : (fun ω => ⨆ j, ⨆ (_ : j ≤ n), ENNReal.ofReal (Y j ω)) =
      fun ω => ENNReal.ofReal (S n ω) := by
    funext ω
    apply le_antisymm
    · exact iSup₂_le fun j hj => ENNReal.ofReal_le_ofReal (rm_ge (fun j => Y j ω) n j hj)
    · obtain ⟨j, hj, e⟩ := rm_exists (fun j => Y j ω) n
      simp only [hS]; rw [e]
      exact le_iSup₂_of_le (f := fun j (_ : j ≤ n) => ENNReal.ofReal (Y j ω)) j hj le_rfl
  rw [hlhs, ← ofReal_integral_eq_lintegral_ofReal (rm_int hY n) (hS0 n), EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae (hS0 n)), hcost]
  exact_mod_cast hfin
