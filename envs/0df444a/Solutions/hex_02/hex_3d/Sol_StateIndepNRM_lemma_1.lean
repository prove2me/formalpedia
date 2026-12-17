-- Prove2me | solution 1 for StateIndepNRM.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:44:01.653649+00:00
-- url     : https://prove2.me/submissions/3bf9fd20-40ee-4da0-b2a1-2ad86686003a

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy
import Theorems.hex_bd.hex_2e.Thm_StateIndepNRM_eq_11

open MeasureTheory Set StateIndepNRM

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    (lo : Fin N → ℝ) (hlo : ∀ n, 0 < lo n)
    (hlol : ∀ n, ∀ t ∈ Icc 0 I.T, lo n ≤ l t n)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P)
    (n : Fin N) :
    ∫ ω, max (I.T - productStockoutTime I.T l n X ω) 0 ∂P ≤
      Real.sqrt (Real.pi * fluidStock I.T l n) / (Real.sqrt 2 * lo n) + 1 / lo n := by
  let F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, l t n
  have hl_int : IntervalIntegrable (fun t => l t n) volume 0 I.T := hl.feasible.integrable n
  have hF_cont : ContinuousOn F (Icc 0 I.T) := by
    have hint_Icc : IntegrableOn (fun t => l t n) (uIcc 0 I.T) volume := by
      rw [uIcc_of_le I.T_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le I.T_pos.le).mp hl_int
    have hc := intervalIntegral.continuousOn_primitive_interval hint_Icc
    rwa [uIcc_of_le I.T_pos.le] at hc
  have hFT_nonneg : 0 ≤ F I.T :=
    intervalIntegral.integral_nonneg I.T_pos.le fun t ht => (hlo n).le.trans (hlol n t ht)
  have hD_mem : (fluidStock I.T l n : ℝ) ∈ Icc (F 0) (F I.T) := by
    refine ⟨?_, ?_⟩
    · simp only [F, intervalIntegral.integral_same]
      exact Nat.cast_nonneg _
    · exact Nat.floor_le hFT_nonneg
  obtain ⟨T', hT', hD⟩ := intermediate_value_Icc I.T_pos.le hF_cont hD_mem
  have h11 := StateIndepNRM.eq_11 I l hl lo hlo hlol P 𝓕 X hX n T' hT' hD
  refine le_trans h11 (add_le_add ?_ le_rfl)
  have hl_int1 : IntervalIntegrable (fun v => l v n) volume 0 T' :=
    hl_int.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hT'))
  rcases Nat.eq_zero_or_pos (fluidStock I.T l n) with hD0 | hD_pos_nat
  · have hD_zero : ∫ v in (0 : ℝ)..T', l v n = 0 := by simpa [F, hD0] using hD
    have hlo_T' : lo n * T' ≤ ∫ v in (0 : ℝ)..T', l v n := by
      have h1 := intervalIntegral.integral_mono_on hT'.1 intervalIntegrable_const hl_int1
        fun v hv => hlol n v ⟨hv.1, le_trans hv.2 hT'.2⟩
      simpa [mul_comm] using h1
    have hT'0 : T' = 0 := by nlinarith [hlo n, hT'.1]
    simp [hT'0, hD0]
  · set D : ℝ := (fluidStock I.T l n : ℝ)
    have hD_pos : 0 < D := Nat.cast_pos.mpr hD_pos_nat
    have hD_eq : ∫ v in (0 : ℝ)..T', l v n = D := hD
    set b : ℝ := (lo n) ^ 2 / (2 * D)
    have hb_pos : 0 < b := div_pos (sq_pos_of_pos (hlo n)) (by positivity)
    -- Step 1: pointwise bound on [0, T']
    have hprim_cont : ContinuousOn (fun t => ∫ v in (0 : ℝ)..t, l v n) (Icc 0 T') :=
      hF_cont.mono (Icc_subset_Icc_right hT'.2)
    have htail_eq : ∀ t ∈ Icc 0 T',
        ∫ v in t..T', l v n = D - ∫ v in (0 : ℝ)..t, l v n := by
      intro t ht
      have ha : IntervalIntegrable (fun v => l v n) volume 0 t :=
        hl_int1.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT'.1] using ht))
      have hb : IntervalIntegrable (fun v => l v n) volume t T' :=
        hl_int1.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hT'.1] using ht))
      linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
    have h_lhs_cont : ContinuousOn
        (fun t => Real.exp (-((∫ v in t..T', l v n) ^ 2 / (2 * ∫ v in (0 : ℝ)..T', l v n))))
        (Icc 0 T') := by
      have h1 : ContinuousOn (fun t =>
          Real.exp (-((D - ∫ v in (0 : ℝ)..t, l v n) ^ 2 / (2 * D)))) (Icc 0 T') :=
        Real.continuous_exp.comp_continuousOn
          ((((continuousOn_const.sub hprim_cont).pow 2).div_const _).neg)
      exact h1.congr fun t ht => by simp [hD_eq, htail_eq t ht]
    have h_lhs_int : IntervalIntegrable
        (fun t => Real.exp (-((∫ v in t..T', l v n) ^ 2 / (2 * ∫ v in (0 : ℝ)..T', l v n))))
        volume 0 T' := h_lhs_cont.intervalIntegrable_of_Icc hT'.1
    have h_rhs_cont : Continuous (fun t => Real.exp (-b * (T' - t) ^ 2)) := by
      fun_prop
    have h_rhs_int : IntervalIntegrable (fun t => Real.exp (-b * (T' - t) ^ 2)) volume 0 T' :=
      h_rhs_cont.intervalIntegrable 0 T'
    have hstep1 :
        ∫ t in (0 : ℝ)..T', Real.exp (-((∫ v in t..T', l v n) ^ 2 /
          (2 * ∫ v in (0 : ℝ)..T', l v n))) ≤
          ∫ t in (0 : ℝ)..T', Real.exp (-b * (T' - t) ^ 2) := by
      refine intervalIntegral.integral_mono_on hT'.1 h_lhs_int h_rhs_int fun t ht => ?_
      rw [hD_eq]
      apply Real.exp_le_exp.mpr
      have hb_int : IntervalIntegrable (fun v => l v n) volume t T' :=
        hl_int1.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hT'.1] using ht))
      have hlo_le : lo n * (T' - t) ≤ ∫ v in t..T', l v n := by
        have h1 := intervalIntegral.integral_mono_on ht.2 intervalIntegrable_const hb_int
          fun v hv => hlol n v ⟨le_trans ht.1 hv.1, le_trans hv.2 hT'.2⟩
        simpa [mul_comm] using h1
      have hnonneg : 0 ≤ lo n * (T' - t) := mul_nonneg (hlo n).le (sub_nonneg.mpr ht.2)
      have hsq : (lo n * (T' - t)) ^ 2 ≤ (∫ v in t..T', l v n) ^ 2 :=
        pow_le_pow_left₀ hnonneg hlo_le 2
      have hdiv : (lo n * (T' - t)) ^ 2 / (2 * D) ≤ (∫ v in t..T', l v n) ^ 2 / (2 * D) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have hbeq : -b * (T' - t) ^ 2 = -((lo n * (T' - t)) ^ 2 / (2 * D)) := by
        simp only [b]; ring
      linarith
    -- Step 2: change of variable s = T' - t and bound by half-line Gaussian integral
    have hstep2 :
        ∫ t in (0 : ℝ)..T', Real.exp (-b * (T' - t) ^ 2) =
          ∫ s in (0 : ℝ)..T', Real.exp (-b * s ^ 2) := by
      have h := intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-b * s ^ 2)) T'
        (a := 0) (b := T')
      simpa using h
    have hstep3 :
        ∫ s in (0 : ℝ)..T', Real.exp (-b * s ^ 2) ≤
          ∫ s in Ioi (0 : ℝ), Real.exp (-b * s ^ 2) := by
      rw [intervalIntegral.integral_of_le hT'.1]
      refine setIntegral_mono_set (integrable_exp_neg_mul_sq hb_pos).integrableOn ?_ ?_
      · exact Filter.Eventually.of_forall fun s => Real.exp_nonneg _
      · exact Filter.Eventually.of_forall fun s hs => hs.1
    have hgauss : ∫ s in Ioi (0 : ℝ), Real.exp (-b * s ^ 2) = Real.sqrt (Real.pi / b) / 2 :=
      integral_gaussian_Ioi b
    have halg : Real.sqrt (Real.pi / b) / 2 = Real.sqrt (Real.pi * D) / (Real.sqrt 2 * lo n) := by
      have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
      have hlo_pos : 0 < lo n := hlo n
      have h2_pos : (0 : ℝ) < 2 := by norm_num
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr h2_pos
      have hfrac : Real.pi / b = (Real.pi * D * 2) / (lo n) ^ 2 := by
        simp only [b]
        field_simp
      rw [hfrac, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hlo_pos.le]
      field_simp
      nlinarith [Real.sq_sqrt h2_pos.le]
    calc ∫ t in (0 : ℝ)..T', Real.exp (-((∫ v in t..T', l v n) ^ 2 /
            (2 * ∫ v in (0 : ℝ)..T', l v n)))
        ≤ ∫ t in (0 : ℝ)..T', Real.exp (-b * (T' - t) ^ 2) := hstep1
      _ = ∫ s in (0 : ℝ)..T', Real.exp (-b * s ^ 2) := hstep2
      _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-b * s ^ 2) := hstep3
      _ = Real.sqrt (Real.pi / b) / 2 := hgauss
      _ = Real.sqrt (Real.pi * D) / (Real.sqrt 2 * lo n) := halg
