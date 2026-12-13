-- Prove2me | solution 1 for PerishableInventory.shelf_life_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:16.436022+00:00
-- url     : https://prove2.me/submissions/56fa41bc-5d0f-45f5-aa1e-97c38bcbf390

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_02.hex_dc.Thm_PerishableInventory_adjusted_target_bound
import Theorems.hex_cd.hex_3e.Thm_PerishableInventory_shelf_life_lower_bound
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-- The newsvendor cost `B` is nonnegative. -/
lemma sla_nvCost_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    0 ≤ nvCost μ h p := by
  unfold nvCost mismatch
  exact integral_nonneg fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _))

/-- Upper bound for one admissible `μ` (m ≥ 1): `C1/C* - 1 ≤ v(m)`. From eq. (10),
`C1 - C* ≤ v(m) B r` with `r ∈ [0, 1]`, and `B ≤ C*`, so `C1 ≤ (1 + v(m)) C*`. -/
lemma sla_term_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 < w) :
    (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1
      ≤ w / (m * h) * (p / (p + h)) ^ m := by
  obtain ⟨S⟩ := demandEnv_nonempty μ
  have H := adjusted_target_bound μ hμ hint m hm h p w hh hp hw.le S _ rfl
  have hB := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw.le
  have hB0 : 0 ≤ nvCost μ h p := sla_nvCost_nonneg μ h p hh.le hp.le
  have hρ0 : 0 < p / (p + h) := div_pos hp (add_pos hp hh)
  have hρ1 : p / (p + h) < 1 := (div_lt_one (add_pos hp hh)).2 (by linarith)
  have hpow : (p / (p + h)) ^ m ≤ (p / (p + h)) ^ (m - 1) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.sub_le m 1)
  have hpm1 : (p / (p + h)) ^ m < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hr1 : (1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  have hY : w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
      ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))
        ≤ w / (m * h) * (p / (p + h)) ^ m * nvCost μ h p := by
    have e : w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
        ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))
          = w / (m * h) * (p / (p + h)) ^ m * nvCost μ h p *
            ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m)) := by ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg hv0 hB0) hr1
  have hC1 : menuCost μ m h p w 1
      ≤ (1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m)) * optCost μ m h p w := by
    have h1 := H.1.trans H.2
    rw [tsub_le_iff_right] at h1
    calc menuCost μ m h p w 1 ≤ _ := h1
      _ ≤ ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m * nvCost μ h p)
            + optCost μ m h p w := by
          gcongr ?_ + _
          exact ENNReal.ofReal_le_ofReal hY
      _ = ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m) * ENNReal.ofReal (nvCost μ h p)
            + optCost μ m h p w := by
          rw [ENNReal.ofReal_mul hv0]
      _ ≤ ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m) * optCost μ m h p w
            + optCost μ m h p w := by
          gcongr
      _ = (1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m)) * optCost μ m h p w := by
          ring
  have hdiv : menuCost μ m h p w 1 / optCost μ m h p w
      ≤ 1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m) :=
    ENNReal.div_le_of_le_mul hC1
  have hfin : (1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have h2 := ENNReal.toReal_mono hfin hdiv
  rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hv0] at h2
  linarith

/-- For m ≥ 1 the supremum is at most `v(m)`; the terms of non-admissible `μ` are `0`. -/
lemma sla_sup_le (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    (⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0),
          (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1)
      ≤ w / (m * h) * (p / (p + h)) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  refine Real.iSup_le (fun μ => Real.iSup_le (fun hprob => Real.iSup_le (fun hμ =>
    Real.iSup_le (fun hint => Real.iSup_le (fun _ => ?_) hv0) hv0) hv0) hv0) hv0
  have := hprob
  exact sla_term_le μ hμ hint m hm h p w hh hp hw

/-- Each admissible term is at most the supremum (the family is bounded above by `v(m)`). -/
lemma sla_le_sup (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (μ : Measure ℝ) (hprob : IsProbabilityMeasure μ) (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hne : optCost μ m h p w ≠ 0) :
    (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1
      ≤ ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0),
          (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  refine le_ciSup_of_le ⟨w / (m * h) * (p / (p + h)) ^ m, ?_⟩ μ ?_
  · rintro _ ⟨ν, rfl⟩
    refine Real.iSup_le (fun hprob' => Real.iSup_le (fun hν =>
      Real.iSup_le (fun hint' => Real.iSup_le (fun _ => ?_) hv0) hv0) hv0) hv0
    have := hprob'
    exact sla_term_le ν hν hint' m hm h p w hh hp hw
  · rw [ciSup_pos hprob, ciSup_pos hμ, ciSup_pos hint, ciSup_pos hne]

/-- Sketch of Theorem 2, eq. (11): `u(m) ≤ v(m)` for m ≥ 1 by eq. (10) and `B ≤ C*`, and
`u(m) ≥ (1 - δ) v(m)` eventually by `shelf_life_lower_bound`; hence `u - v = o(v)`. -/
theorem solution (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0),
          (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1)
      (fun m : ℕ => w / (m * h) * (p / (p + h)) ^ m) := by
  unfold Asymptotics.IsEquivalent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [shelf_life_lower_bound h p w hh hp hw c hc, eventually_ge_atTop 1]
    with m hlow hm
  obtain ⟨μ, hprob, hμ, hint, hne, hle⟩ := hlow
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  have hup := sla_sup_le m hm h p w hh hp hw
  have hlo := sla_le_sup m hm h p w hh hp hw μ hprob hμ hint hne
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith), abs_of_nonneg hv0]
  linarith
