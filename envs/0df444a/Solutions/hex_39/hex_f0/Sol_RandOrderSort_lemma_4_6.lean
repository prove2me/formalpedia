-- Prove2me | solution 1 for RandOrderSort.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:23:29.262431+00:00
-- url     : https://prove2.me/submissions/2ad52129-8ed7-4376-ba6e-7d60ac8fdcfe

import Mathlib

section
namespace RandOrderSort.Dev.L46
open scoped Classical

lemma geom_two (m : ℕ) : ∑ e ∈ Finset.range m, (2:ℝ) ^ e ≤ 2 ^ m := by
  have := geom_sum_eq (show (2:ℝ) ≠ 1 by norm_num) m
  rw [this]; norm_num

lemma pointwise (lam : ℝ) (hl : 0 < lam) (e0 E₀ : ℕ) (P : ℕ → Prop) :
    Real.exp (lam * ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (if P e then 1 else 0)) ≤
      Real.exp (lam * 2 ^ e0) * (1 + ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
        if P e then Real.exp (2 * lam * 2 ^ e) else 0) := by
  have hS : 0 ≤ ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
        (if P e then Real.exp (2 * lam * 2 ^ e) else 0) :=
    Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity)
  have hc : 1 ≤ Real.exp (lam * 2 ^ e0) := Real.one_le_exp (by positivity)
  set F := (Finset.range E₀).filter (fun e => e0 ≤ e ∧ P e) with hF
  by_cases hFe : F = ∅
  · have hsub : ∀ e ∈ Finset.range E₀, P e → e < e0 := by
      intro e he hP
      by_contra hlt
      have : e ∈ F := by simp [hF, Finset.mem_filter] at he ⊢; exact ⟨he, by omega, hP⟩
      rw [hFe] at this; simp at this
    have : ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (if P e then 1 else 0) ≤ 2 ^ e0 := by
      calc _ ≤ ∑ e ∈ Finset.range e0, (2:ℝ) ^ e := by
            calc ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (if P e then 1 else 0)
                = ∑ e ∈ (Finset.range E₀).filter P, (2:ℝ) ^ e := by
                  rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
              _ ≤ ∑ e ∈ Finset.range e0, (2:ℝ) ^ e := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro e he; simp only [Finset.mem_filter] at he
                    simp only [Finset.mem_range]; exact hsub e he.1 he.2
                  · intro e _ _; positivity
        _ ≤ _ := geom_two e0
    calc _ ≤ Real.exp (lam * 2 ^ e0) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := by nlinarith
  · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
    set m := F.max' hne with hm
    have hmF : m ∈ F := Finset.max'_mem F hne
    have hmF' := hmF; simp only [hF, Finset.mem_filter, Finset.mem_range] at hmF'
    have hle : ∀ e ∈ Finset.range E₀, P e → e < m + 1 := by
      intro e he hP
      by_cases h0 : e0 ≤ e
      · have : e ∈ F := by simp [hF, Finset.mem_filter] at he ⊢; exact ⟨he, h0, hP⟩
        have := Finset.le_max' F e this; omega
      · omega
    have hs : ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (if P e then 1 else 0) ≤ 2 * 2 ^ m := by
      calc ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (if P e then 1 else 0)
          = ∑ e ∈ (Finset.range E₀).filter P, (2:ℝ) ^ e := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
        _ ≤ ∑ e ∈ Finset.range (m+1), (2:ℝ) ^ e := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he; simp only [Finset.mem_filter] at he
              simp only [Finset.mem_range]; exact hle e he.1 he.2
            · intro e _ _; positivity
        _ ≤ 2 ^ (m+1) := geom_two (m+1)
        _ = 2 * 2 ^ m := by ring
    have hterm : Real.exp (2 * lam * 2 ^ m) ≤ ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
        (if P e then Real.exp (2 * lam * 2 ^ e) else 0) := by
      have hm' : m ∈ (Finset.range E₀).filter (fun e => e0 ≤ e) := by
        simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hmF'.1, hmF'.2.1⟩
      have := Finset.single_le_sum (f := fun e => if P e then Real.exp (2 * lam * 2 ^ e) else 0)
        (fun e _ => by split_ifs <;> positivity) hm'
      simpa [hmF'.2.2] using this
    calc _ ≤ Real.exp (2 * lam * 2 ^ m) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := by nlinarith

end RandOrderSort.Dev.L46
end

section
open MeasureTheory

namespace RandOrderSort
open scoped Classical

theorem chk_lemma_4_6 : ∀ (A a h c η : ℝ), 0 < A → 0 < a → 0 < h → 0 < c → 0 < η → η < a / (2 * c) →
    ∃ K : ℝ, ∀ (Ω : Type*) (mΩ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (H : MeasurableSpace Ω), H ≤ mΩ → ∀ E : ℕ → Set Ω, (∀ e, MeasurableSet (E e)) →
        (∀ e : ℕ, h ≤ 2 ^ e → ∀ G, MeasurableSet[H] G →
          μ (E e ∩ G) ≤ ENNReal.ofReal (A * Real.exp (-(a * 2 ^ e))) * μ G) →
        ∀ (E₀ : ℕ) (G : Set Ω), MeasurableSet[H] G →
          ∫⁻ ω in G, ENNReal.ofReal (Real.exp (η * c *
              ∑ e ∈ Finset.range E₀, (2 : ℝ) ^ e * (E e).indicator (fun _ => (1 : ℝ)) ω)) ∂μ ≤
            ENNReal.ofReal K * μ G := by
  intro A a h c η hA ha hh hc hη hηa
  have hlam : 0 < η * c := mul_pos hη hc
  have h2 : 2 * (η * c) < a := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * c)).mp hηa
    nlinarith
  set lam := η * c with hlamdef
  set δ := a - 2 * lam with hδ
  have hδp : 0 < δ := by linarith
  obtain ⟨e0, he0⟩ : ∃ e0 : ℕ, h ≤ 2 ^ e0 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt h (show (1:ℝ) < 2 by norm_num)
    exact ⟨n, hn.le⟩
  have hsum : Summable (fun e : ℕ => Real.exp (-(δ * 2 ^ e))) := by
    refine Summable.of_nonneg_of_le (fun e => (Real.exp_pos _).le) (fun e => ?_)
      (summable_geometric_of_lt_one (r := Real.exp (-δ)) (by positivity)
        (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : ((e:ℝ) + 1) ≤ 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self
    have : (e:ℝ) * δ ≤ δ * 2 ^ e := by nlinarith
    push_cast; nlinarith
  set T := ∑' e : ℕ, Real.exp (-(δ * 2 ^ e)) with hT
  have hT0 : 0 ≤ T := tsum_nonneg (fun e => (Real.exp_pos _).le)
  refine ⟨Real.exp (lam * 2 ^ e0) * (1 + A * T), ?_⟩
  intro Ω mΩ μ _ H hH E hE hP E₀ G hG
  have hGm : @MeasurableSet Ω mΩ G := hH G hG
  have hE' : ∀ e, @MeasurableSet Ω mΩ (E e) := fun e => hH _ (hE e)
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (lam *
        ∑ e ∈ Finset.range E₀, (2 : ℝ) ^ e * (E e).indicator (fun _ => (1 : ℝ)) ω)) ≤
      ENNReal.ofReal (Real.exp (lam * 2 ^ e0)) * (1 + ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
        (E e).indicator (fun _ => ENNReal.ofReal (Real.exp (2 * lam * 2 ^ e))) ω) := by
    intro ω
    have := Dev.L46.pointwise lam hlam e0 E₀ (fun e => ω ∈ E e)
    have h1 : ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (E e).indicator (fun _ => (1 : ℝ)) ω =
        ∑ e ∈ Finset.range E₀, (2:ℝ) ^ e * (if ω ∈ E e then 1 else 0) := by
      apply Finset.sum_congr rfl; intro e _; simp [Set.indicator_apply]
    rw [h1]
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr
    rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity))]
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by split_ifs <;> positivity)]
    simp only [ENNReal.ofReal_one]
    gcongr with e he
    by_cases hω : ω ∈ E e <;> simp [hω, Set.indicator_apply]
  calc ∫⁻ ω in G, ENNReal.ofReal (Real.exp (lam *
          ∑ e ∈ Finset.range E₀, (2 : ℝ) ^ e * (E e).indicator (fun _ => (1 : ℝ)) ω)) ∂μ
      ≤ ∫⁻ ω in G, ENNReal.ofReal (Real.exp (lam * 2 ^ e0)) * (1 +
          ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
            (E e).indicator (fun _ => ENNReal.ofReal (Real.exp (2 * lam * 2 ^ e))) ω) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (lam * 2 ^ e0)) * (μ G +
          ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
            ENNReal.ofReal (Real.exp (2 * lam * 2 ^ e)) * μ (E e ∩ G)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_finsetSum]
        · simp only [one_mul]; congr 1
          apply Finset.sum_congr rfl; intro e _
          rw [lintegral_indicator_const (hE' e), Measure.restrict_apply (hE' e)]
        · intro e _; exact measurable_const.indicator (hE' e)
    _ ≤ ENNReal.ofReal (Real.exp (lam * 2 ^ e0)) * (μ G +
          ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
            ENNReal.ofReal (A * Real.exp (-(δ * 2 ^ e))) * μ G) := by
        refine mul_le_mul' le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun e he => ?_))
        have he' : e0 ≤ e := (Finset.mem_filter.mp he).2
        have hhe : h ≤ 2 ^ e := he0.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) he')
        calc ENNReal.ofReal (Real.exp (2 * lam * 2 ^ e)) * μ (E e ∩ G)
            ≤ ENNReal.ofReal (Real.exp (2 * lam * 2 ^ e)) *
              (ENNReal.ofReal (A * Real.exp (-(a * 2 ^ e))) * μ G) := by
              gcongr; exact hP e hhe G hG
          _ = ENNReal.ofReal (A * Real.exp (-(δ * 2 ^ e))) * μ G := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 2
              rw [mul_left_comm, ← Real.exp_add]
              congr 2; simp only [hδ]; ring
    _ ≤ ENNReal.ofReal (Real.exp (lam * 2 ^ e0) * (1 + A * T)) * μ G := by
        have hsumle : ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
            ENNReal.ofReal (A * Real.exp (-(δ * 2 ^ e))) ≤ ENNReal.ofReal (A * T) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [hT, ← tsum_mul_left]
          refine (Summable.sum_le_tsum _ (fun e _ => by positivity) ?_)
          exact (hsum.mul_left A)
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← Finset.sum_mul]
        refine le_of_le_of_eq (mul_le_mul' le_rfl ?_) (mul_assoc _ _ _).symm
        calc μ G + (∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
              ENNReal.ofReal (A * Real.exp (-(δ * 2 ^ e)))) * μ G
            = (1 + ∑ e ∈ (Finset.range E₀).filter (fun e => e0 ≤ e),
              ENNReal.ofReal (A * Real.exp (-(δ * 2 ^ e)))) * μ G := by ring
          _ ≤ (1 + ENNReal.ofReal (A * T)) * μ G := by gcongr
          _ = ENNReal.ofReal (1 + A * T) * μ G := by
              rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]

end RandOrderSort
end

theorem solution : type_of% @RandOrderSort.chk_lemma_4_6 := @RandOrderSort.chk_lemma_4_6
