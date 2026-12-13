-- Prove2me | solution 1 for PerishableInventory.adjusted_target_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:03.352688+00:00
-- url     : https://prove2.me/submissions/fd97991f-5155-4fd7-a180-8563bf6e191a

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_6b.hex_35.Thm_PerishableInventory_adjusted_target_lower_bound
import Theorems.hex_6f.hex_db.Thm_PerishableInventory_moved_windows_expiry_bound
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Sketch for `adjusted_target_bound` (Theorem 2, eq. (10)). It reduces the theorem to the OPEN
child items `adjusted_target_lower_bound` (Step 1) and `moved_windows_expiry_bound` (Step 2),
plus the PROVED item `base_stock_average_cost`. -/

/-- The best base-stock cost is at most the cost of any constant target. -/
theorem atb_menu_le_avg (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (S : DemandEnv μ) (s : ℝ) :
    menuCost μ m h p w 1 ≤ avgCost S m h p w (fun _ _ => s) := by
  unfold menuCost
  exact iInf_le_of_le S (iInf_le_of_le {s} (iInf_le_of_le (Finset.card_singleton s).le
    (iInf_le_of_le ⟨fun _ _ => s, fun _ => measurable_const⟩
      (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self s) le_rfl))))

/-- The newsvendor target meets the critical fractile: `p / (p + h) ≤ F(z*)`. -/
theorem atb_cdf_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 < h)
    (hp : 0 < p) : p / (p + h) ≤ (μ (Set.Iic (nvTarget μ h p))).toReal := by
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcdf : ∀ y, (μ (Set.Iic y)).toReal = cdf μ y := fun y => by
    rw [cdf_eq_real, measureReal_def]
  have hne : {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}.Nonempty := by
    obtain ⟨y, hy1, hy2⟩ :=
      (((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hρ1)).and (eventually_ge_atTop 0)).exists
    exact ⟨y, hy2, by rw [hcdf]; exact hy1.le⟩
  unfold nvTarget
  set z := sInf {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal}
  have hrc : Tendsto (cdf μ) (𝓝[>] z) (𝓝 (cdf μ z)) :=
    ((cdf μ).right_continuous z).tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ y in 𝓝[>] z, p / (p + h) ≤ cdf μ y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    rw [← hcdf]
    exact ha.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.Iic_subset_Iic.2 hay.le)))
  rw [hcdf]
  exact ge_of_tendsto hrc hev

/-- `h E(s - D)⁺ ≤ g(z)` for `s ≤ z`. -/
theorem atb_shortfall_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (s z : ℝ) (hsz : s ≤ z) :
    h * ∫ y, max 0 (s - y) ∂μ ≤ mismatch μ h p z := by
  have hposI : ∀ s : ℝ, Integrable (fun y : ℝ => max 0 (s - y)) μ := by
    intro s
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have hneg : Integrable (fun y : ℝ => max 0 (y - z)) μ := by
    have := (hint.sub (integrable_const z)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have hmono : ∫ y, max 0 (s - y) ∂μ ≤ ∫ y, max 0 (z - y) ∂μ :=
    integral_mono (hposI s) (hposI z) (fun y => max_le_max le_rfl (by linarith))
  have hAB : h * ∫ y, max 0 (z - y) ∂μ ≤ mismatch μ h p z := by
    unfold mismatch
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun y => mul_nonneg hh.le (le_max_left _ _))
    · exact ((hposI z).const_mul h).add (hneg.const_mul p)
    · exact Eventually.of_forall
        (fun y => le_add_of_nonneg_right (mul_nonneg hp.le (le_max_left _ _)))
  exact (mul_le_mul_of_nonneg_left hmono hh.le).trans hAB

/-- Real-number core of the second conjunct. -/
theorem atb_real (ρ w h B E1 E2 W g : ℝ) (m : ℕ) (hm : 1 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hw : 0 ≤ w) (hh : 0 < h) (hE2B : h * E2 ≤ B)
    (hW : W ≤ (1 - ρ) / (1 - ρ ^ m) * E1 +
      (1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * E2) :
    g + w * W ≤ (g + (1 - ρ) / (1 - ρ ^ m) * w * E1) +
      w * B / (m * h) * ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hρm : ρ ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have hρq : ρ ^ (m - 1) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hD : 0 < 1 - ρ ^ m := by linarith
  have hpow : ρ ^ m = ρ ^ (m - 1) * ρ := by
    rw [← pow_succ]; congr 1; omega
  -- (1 - λ) ρ^(m-1) = ρ^m (1 - ρ^(m-1)) / (1 - ρ^m)
  have hK : (1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1)
      = ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m)) := by
    have hDne : 1 - ρ ^ (m - 1) * ρ ≠ 0 := by rw [← hpow]; exact hD.ne'
    rw [hpow]
    generalize ρ ^ (m - 1) = q at hDne ⊢
    rw [one_sub_div hDne, div_mul_eq_mul_div, mul_div_assoc']
    congr 1
    ring
  have hK0 : 0 ≤ ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m)) :=
    mul_nonneg (pow_nonneg hρ0 _) (div_nonneg (by linarith) hD.le)
  have hE2 : E2 ≤ B / h := by rw [le_div_iff₀ hh]; linarith
  have h1 : w * W ≤ w * ((1 - ρ) / (1 - ρ ^ m) * E1) +
      w * ((1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * E2) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hW hw
  have h2 : w * ((1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * E2)
      ≤ w * B / (m * h) * ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m)) := by
    calc w * ((1 - (1 - ρ) / (1 - ρ ^ m)) * ρ ^ (m - 1) / m * E2)
        = w * (ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m))) / m * E2 := by rw [← hK]; ring
      _ ≤ w * (ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m))) / m * (B / h) :=
          mul_le_mul_of_nonneg_left hE2 (div_nonneg (mul_nonneg hw hK0) hm0.le)
      _ = w * B / (m * h) * ρ ^ m * ((1 - ρ ^ (m - 1)) / (1 - ρ ^ m)) := by ring
  have h3 : w * ((1 - ρ) / (1 - ρ ^ m) * E1) = (1 - ρ) / (1 - ρ ^ m) * w * E1 := by ring
  linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (sAdj : ℝ)
    (hsAdj : sAdj = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) :
    menuCost μ m h p w 1 - optCost μ m h p w
        ≤ avgCost S m h p w (fun _ _ => sAdj) - optCost μ m h p w ∧
      avgCost S m h p w (fun _ _ => sAdj) - optCost μ m h p w
        ≤ ENNReal.ofReal (w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
            ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))) := by
  refine ⟨tsub_le_tsub_right (atb_menu_le_avg μ m h p w S sAdj) _, ?_⟩
  have hρ0 : 0 ≤ p / (p + h) := div_nonneg hp.le (by linarith)
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hρm : (p / (p + h)) ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have hlam0 : 0 ≤ (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) :=
    div_nonneg (by linarith) (by linarith)
  -- 0 ≤ sAdj ≤ z*
  have hs0 : 0 ≤ sAdj := by rw [hsAdj]; exact Real.sInf_nonneg (fun y hy => hy.1)
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  have hsz : sAdj ≤ nvTarget μ h p := by
    rw [hsAdj]
    refine csInf_le ⟨0, fun y hy => hy.1⟩ ⟨hz0, ?_⟩
    have hF := atb_cdf_ge μ h p hh hp
    have e : (p + h) * (p / (p + h)) = p := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ p + h)
    have h2 : 0 ≤ (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ nvTarget μ h p}).toReal :=
      mul_nonneg (mul_nonneg hlam0 hw) ENNReal.toReal_nonneg
    linarith
  -- the imported steps
  obtain ⟨W, hT, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S sAdj hs0
  have hW := moved_windows_expiry_bound μ hμ hint m hm h p hh hp S sAdj hs0 hsz W hT
  have hLB := adjusted_target_lower_bound μ hμ hint m hm h p w hh hp hw S sAdj hsAdj
  have hE2 : h * ∫ y, max 0 (sAdj - y) ∂μ ≤ nvCost μ h p :=
    atb_shortfall_le μ hint h p hh hp sAdj (nvTarget μ h p) hsz
  have hR := atb_real (p / (p + h)) w h (nvCost μ h p)
    (∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P) (∫ y, max 0 (sAdj - y) ∂μ) W
    (mismatch μ h p sAdj) m hm hρ0 hρ1 hw hh hE2 hW
  rw [hC, tsub_le_iff_right]
  refine (ENNReal.ofReal_le_ofReal hR).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [add_comm]
  exact add_le_add le_rfl hLB
