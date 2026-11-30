-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_margin_bound_quadratic_classes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:14.626779+00:00
-- url     : https://prove2.me/submissions/c8b34671-0527-4c4e-95ab-3a38fb8d90eb

import Mathlib
import Theorems.hex_23.hex_fd.Thm_FoundationsML_MultiClass_margin_bound_data_dependent_scale
import Theorems.hex_d0.hex_44.Thm_FoundationsML_MultiClass_multiclass_margin_rademacher_quadratic_bound_bounded_class

open MeasureTheory ProbabilityTheory Finset

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι] {l : ℕ}
    (P : Measure (S × Fin (l + 2))) [IsProbabilityMeasure P]
    (f : ι → S → Fin (l + 2) → ℝ) (hfm : ∀ j y, Measurable fun x => f j x y)
    (hfb : ∃ B : ℝ, ∀ j x y, |f j x y| ≤ B) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    let m : ι → S × Fin (l + 2) → ℝ := fun j z =>
      f j z.1 z.2 - univ.sup' univ_nonempty fun r : Fin (l + 1) => f j z.1 (z.2.succAbove r)
    let RnF : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ jy : ι × Fin (l + 2),
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2|
        ∂(Measure.pi fun _ : Fin n => P)
    (Measure.pi fun _ : Fin n => P)
      {Z : Fin n → S × Fin (l + 2) | ∃ j, (P {z | m j z ≤ 0}).toReal >
        (⨅ δ : Set.Ioc (0 : ℝ) 1, ((1 / (n : ℝ)) * ∑ i, (if m j (Z i) ≤ δ then (1 : ℝ) else 0) +
          8 * ((l + 2) * (2 * (l + 2) - 1)) / δ * RnF +
          Real.sqrt (Real.log (Real.logb 2 (2 / δ)) / n))) + t / Real.sqrt n} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2)) := by
  classical
  intro m RnF
  obtain ⟨B, hB⟩ := hfb
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM0 : (0 : ℝ) ≤ (l + 2) * (2 * (l + 2) - 1) := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  -- measurability and boundedness of the margins
  have hmm : ∀ j, Measurable (m j) := by
    intro j
    refine measurable_from_prod_countable_left (f := m j) fun y => ?_
    have e : (fun x => univ.sup' univ_nonempty fun r : Fin (l + 1) => f j x (y.succAbove r)) =
        univ.sup' univ_nonempty (fun (r : Fin (l + 1)) x => f j x (y.succAbove r)) :=
      funext fun x => by rw [Finset.sup'_apply]
    show Measurable fun x => f j x y - univ.sup' univ_nonempty fun r : Fin (l + 1) => f j x (y.succAbove r)
    have hs : Measurable (fun x => univ.sup' univ_nonempty fun r : Fin (l + 1) => f j x (y.succAbove r)) := by
      rw [e]; exact Finset.measurable_sup' _ fun r _ => hfm j _
    exact (hfm j y).sub hs
  have hmb : ∀ j z, |m j z| ≤ B + B := by
    intro j z
    obtain ⟨r, -, hr⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (l + 1)))
      (fun r => f j z.1 (z.2.succAbove r))
    show |f j z.1 z.2 - univ.sup' univ_nonempty fun r : Fin (l + 1) => f j z.1 (z.2.succAbove r)| ≤ _
    rw [hr]; exact (abs_sub _ _).trans (add_le_add (hB _ _ _) (hB _ _ _))
  -- the ramp
  let φ1 : ℝ → ℝ := fun x => max 0 (min 1 (1 - x))
  have hlip1 : ∀ x y, |φ1 x - φ1 y| ≤ 1 * |x - y| := by
    intro x y
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_))
    rw [one_mul, show 1 - x - (1 - y) = -(x - y) by ring, abs_neg]
  have ha1 : Antitone φ1 := fun a b h => max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hind1 : ∀ x, Set.indicator (Set.Iic (0 : ℝ)) 1 x ≤ φ1 x := by
    intro x
    by_cases hx : x ≤ 0
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx)]
      simp only [Pi.one_apply, φ1]
      rw [min_eq_left (by linarith)]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from hx)]; exact le_max_left _ _
  have h2 := (FoundationsML.MultiClass.margin_bound_data_dependent_scale P m hmm ⟨B + B, hmb⟩ φ1 1
    zero_le_one ha1 hlip1 hind1 n hn t ht).1
  -- complexity comparison
  set Rm : ℝ := ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * m j (Z i)|
        ∂(Measure.pi fun _ : Fin n => P) with hRm
  have hscale : ∀ (κ : Type) [Nonempty κ] (g : κ → ℝ),
      (⨆ a, |(1 / (n : ℝ)) * g a|) = (1 / (n : ℝ)) * ⨆ a, |g a| := by
    intro κ _ g
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    congr 1; funext a; rw [abs_mul, abs_of_pos (by positivity)]
  have hpt : ∀ Z : Fin n → S × Fin (l + 2),
      (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * m j (Z i)| ≤
      ((l + 2) * (2 * (l + 2) - 1)) * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ jy : ι × Fin (l + 2),
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2|) := by
    intro Z
    have h := FoundationsML.MultiClass.multiclass_margin_rademacher_quadratic_bound_bounded_class
      f (fun i => (Z i).1) (fun i => (Z i).2) ⟨B, hB⟩
    dsimp only at h
    simp only [hscale, ← mul_sum]
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / n by positivity)
    calc (2 ^ n : ℝ)⁻¹ * ((1 / (n : ℝ)) * ∑ σ : Fin n → Bool,
          ⨆ j : ι, |∑ i, (if σ i then (1 : ℝ) else -1) * m j (Z i)|)
        = 1 / (n : ℝ) * ((2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
          ⨆ j : ι, |∑ i, (if σ i then (1 : ℝ) else -1) * m j (Z i)|) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hRle : Rm ≤ ((l + 2) * (2 * (l + 2) - 1)) * RnF := by
    have hint : Integrable (fun Z : Fin n → S × Fin (l + 2) => (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ jy : ι × Fin (l + 2),
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2|)
        (Measure.pi fun _ : Fin n => P) := by
      refine Integrable.of_bound ?_ B (ae_of_all _ fun Z => ?_)
      · refine (measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)).aestronglyMeasurable
        refine Measurable.iSup fun jy => (measurable_const.mul
          (Finset.measurable_sum _ fun i _ => ?_)).abs
        exact measurable_const.mul ((hfm jy.1 jy.2).comp (measurable_fst.comp (measurable_pi_apply i)))
      · have hsg : ∀ (σ : Fin n → Bool) (jy : ι × Fin (l + 2)),
            |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2| ≤ B := by
          intro σ jy
          rw [abs_mul, abs_of_pos (one_div_pos.2 hn')]
          calc 1 / (n : ℝ) * |∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2|
              ≤ 1 / (n : ℝ) * ∑ _i : Fin n, B := by
                refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum fun i _ => ?_)) (by positivity)
                rw [abs_mul]; split_ifs <;> simp [hB]
            _ = B := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
        have hnn : 0 ≤ (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool, ⨆ jy : ι × Fin (l + 2),
            |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2| :=
          mul_nonneg (by positivity) (sum_nonneg fun σ _ => Real.iSup_nonneg fun _ => abs_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ _σ : Fin n → Bool, B :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ciSup_le fun jy => hsg σ jy)
                (by positivity)
          _ = B := by
              simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul]; push_cast; field_simp
    rw [hRm, show RnF = ∫ Z, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ jy : ι × Fin (l + 2),
          |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * f jy.1 (Z i).1 jy.2|
        ∂(Measure.pi fun _ : Fin n => P) from rfl, ← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun Z => mul_nonneg (by positivity)
      (sum_nonneg fun σ _ => Real.iSup_nonneg fun _ => abs_nonneg _)) (hint.const_mul _)
      (ae_of_all _ hpt)
  have hRm0 : 0 ≤ Rm := integral_nonneg fun Z => mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => Real.iSup_nonneg fun _ => abs_nonneg _)
  -- inclusion
  refine (measure_mono ?_).trans h2
  rintro Z ⟨j, hj⟩
  refine ⟨j, lt_of_le_of_lt (add_le_add ?_ le_rfl) hj⟩
  refine ciInf_mono ⟨0, ?_⟩ fun δ => ?_
  · rintro _ ⟨δ, rfl⟩
    have h1 : 0 ≤ (1 / (n : ℝ)) * ∑ i, φ1 (m j (Z i) / δ) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => le_max_left _ _)
    have h2 : 0 ≤ 8 * 1 / (δ : ℝ) * Rm := mul_nonneg (div_nonneg (by norm_num) δ.2.1.le) hRm0
    have h3 := Real.sqrt_nonneg (Real.log (Real.logb 2 (2 / (δ : ℝ))) / n)
    linarith
  · have hδ0 : 0 < (δ : ℝ) := δ.2.1
    have hPn : (1 / (n : ℝ)) * ∑ i, φ1 (m j (Z i) / δ) ≤
        (1 / (n : ℝ)) * ∑ i, (if m j (Z i) ≤ δ then (1 : ℝ) else 0) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      split_ifs with h
      · exact max_le zero_le_one (min_le_left _ _)
      · push Not at h
        have : 1 < m j (Z i) / δ := by rw [lt_div_iff₀ hδ0]; linarith
        simp only [φ1]; rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    have hC : 8 * 1 / (δ : ℝ) * Rm ≤ 8 * ((l + 2) * (2 * (l + 2) - 1)) / δ * RnF := by
      have h8 : 0 ≤ 8 / (δ : ℝ) := div_nonneg (by norm_num) hδ0.le
      have := mul_le_mul_of_nonneg_left hRle h8
      calc 8 * 1 / (δ : ℝ) * Rm = 8 / δ * Rm := by ring
        _ ≤ 8 / δ * (((l + 2) * (2 * (l + 2) - 1)) * RnF) := this
        _ = _ := by ring
    linarith
