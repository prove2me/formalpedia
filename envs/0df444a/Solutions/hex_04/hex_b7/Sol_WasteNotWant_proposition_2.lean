-- Prove2me | solution 1 for WasteNotWant.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:48:28.104863+00:00
-- url     : https://prove2.me/submissions/fb1fce94-9fac-4499-b515-0c6f6a1d62b9

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WasteNotWant_Model
import Theorems.hex_8d.hex_86.Thm_WasteNotWant_benchmark_optimal
import Theorems.hex_70.hex_e8.Thm_WasteNotWant_lemma_1
import Theorems.hex_60.hex_b2.Thm_WasteNotWant_proposition_1

open MeasureTheory ProbabilityTheory WasteNotWant

namespace WasteNotWantProp2Aux

lemma integrable_of_continuous {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr hμ.compl_Icc_null] with y hy
  exact hC y (by simpa using hy)

lemma cdf_eq_measureReal_Iic {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) (x : ℝ) :
    cdf μ x = μ.real (Set.Iic x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [ProbabilityTheory.cdf_eq_real, Measure.real]

lemma threshold_lt (P : Params) : threshold P < P.pf - P.c - P.cm := by
  have hcm_c : 0 < P.cm + P.c := by linarith [P.c_nonneg, P.cm_pos]
  have hmargin : 0 < P.pf - P.c - P.cm := by linarith [P.c_add_cm_lt_pf]
  unfold threshold
  have h1 : (P.pf / (P.cm + P.c) - 1) * P.c * (P.cm + P.c) =
      (P.pf - P.c - P.cm) * P.c := by
    field_simp [hcm_c.ne']
    ring
  have h2 : (P.pf - P.c - P.cm) * P.c < (P.pf - P.c - P.cm) * (P.cm + P.c) := by
    nlinarith [P.cm_pos]
  nlinarith

lemma deadstockGoods_mono (P : Params) {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    {u₁ u₂ : ℝ} (hle : u₁ ≤ u₂) :
    deadstockGoods P μ u₁ ≤ deadstockGoods P μ u₂ := by
  have hint1 : Integrable (fun y => max (u₁ - demand P y) 0) μ :=
    integrable_of_continuous hμ ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
  have hint2 : Integrable (fun y => max (u₂ - demand P y) 0) μ :=
    integrable_of_continuous hμ ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
  exact integral_mono hint1 hint2 fun y => max_le_max_right 0 (by linarith)

lemma deadstockGoods_strictMono (P : Params) {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b)
    {u₁ u₂ : ℝ} (hlt : u₁ < u₂) (hcdf : 0 < cdf μ (u₁ / (1 - P.pf))) :
    deadstockGoods P μ u₁ < deadstockGoods P μ u₂ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hk : 0 < 1 - P.pf := by linarith [P.pf_lt_one]
  have hint1 : Integrable (fun y => max (u₁ - demand P y) 0) μ :=
    integrable_of_continuous hμ ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
  have hint2 : Integrable (fun y => max (u₂ - demand P y) 0) μ :=
    integrable_of_continuous hμ ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
  let L : ℝ → ℝ := (Set.Iic (u₁ / (1 - P.pf))).indicator (fun _ => u₂ - u₁)
  have hintL : Integrable L μ := (integrable_const (u₂ - u₁)).indicator measurableSet_Iic
  have hpt : ∀ y, max (u₁ - demand P y) 0 + L y ≤ max (u₂ - demand P y) 0 := by
    intro y
    by_cases hy : y ∈ Set.Iic (u₁ / (1 - P.pf))
    · have hy' : y ≤ u₁ / (1 - P.pf) := hy
      have hdy : demand P y ≤ u₁ := (le_div_iff₀' hk).mp hy'
      simp only [L, Set.indicator_of_mem hy]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · simp only [L, Set.indicator_of_notMem hy, add_zero]
      exact max_le_max_right 0 (by linarith)
  have hmono : ∫ y, (max (u₁ - demand P y) 0 + L y) ∂μ ≤ ∫ y, max (u₂ - demand P y) 0 ∂μ :=
    integral_mono (hint1.add hintL) hint2 hpt
  rw [integral_add hint1 hintL] at hmono
  have hIL : ∫ y, L y ∂μ = (u₂ - u₁) * cdf μ (u₁ / (1 - P.pf)) := by
    simp only [L, integral_indicator_const _ measurableSet_Iic, smul_eq_mul,
      ← cdf_eq_measureReal_Iic hμ, mul_comm]
  have hpos : 0 < (u₂ - u₁) * cdf μ (u₁ / (1 - P.pf)) := mul_pos (by linarith) hcdf
  unfold deadstockGoods
  linarith

lemma deadstockFabricQR_eq_sub (P : Params) {μ : Measure ℝ} {a b δ x q : ℝ}
    (hμ : IsMarketLaw μ a b) (hδ : 0 < δ) (hopt : IsQROptimal P μ δ x q) :
    deadstockFabricQR P μ δ x q = deadstockGoods P μ x - deadstockGoods P μ q := by
  rcases lt_or_ge δ (threshold P) with hlt | hge
  · have hpos : 0 < P.pf - (P.c + δ) := by linarith [threshold_lt P, P.cm_pos]
    have hqx : q ≤ x := hopt.1.2
    have hpt : (fun y => max (x - q - stage2Rule P δ x q y) 0) =
        (fun y => max (x - demand P y) 0 - max (q - demand P y) 0) := by
      funext y
      unfold stage2Rule
      rw [if_pos hpos]
      rcases le_total (demand P y) q with h1 | h1
      · have h2 : demand P y ≤ x := le_trans h1 hqx
        have hs : min (max (demand P y - q) 0) (x - q) = 0 := by
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        rw [hs, sub_zero, max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]
        ring
      · rcases le_total (demand P y) x with h2 | h2
        · have hs : min (max (demand P y - q) 0) (x - q) = demand P y - q := by
            rw [max_eq_left (by linarith), min_eq_left (by linarith)]
          rw [hs, max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_right (by linarith)]
          ring
        · have hs : min (max (demand P y - q) 0) (x - q) = x - q := by
            rw [max_eq_left (by linarith), min_eq_right (by linarith)]
          rw [hs, sub_self, max_self, max_eq_right (by linarith), max_eq_right (by linarith)]
          ring
    have hint_x : Integrable (fun y => max (x - demand P y) 0) μ :=
      integrable_of_continuous hμ ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
    have hint_q : Integrable (fun y => max (q - demand P y) 0) μ :=
      integrable_of_continuous hμ ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const)
    unfold deadstockFabricQR deadstockGoods
    rw [hpt, integral_sub hint_x hint_q]
  · have h_eq := (((lemma_1 P hμ hδ).2 hge).1 x q).mp hopt
    have hs2 := ((lemma_1 P hμ hδ).2 hge).2.2 x q hopt
    rw [h_eq.2] at hs2 ⊢
    unfold deadstockFabricQR
    simp [hs2]

lemma cdf_x_pos_of_qrOptimal (P : Params) {μ : Measure ℝ} {a b δ x q : ℝ}
    (hμ : IsMarketLaw μ a b) (hδ : 0 < δ) (hopt : IsQROptimal P μ δ x q) :
    0 < cdf μ (x / (1 - P.pf)) := by
  have hpf : 0 < P.pf := by linarith [P.c_nonneg, P.cm_pos, P.c_add_cm_lt_pf]
  rcases lt_or_ge δ (threshold P) with hlt | hge
  · have h_eq := (((lemma_1 P hμ hδ).1 hlt).1 x q).mp hopt
    rw [h_eq.1]
    have hd : 0 < P.pf - P.c - δ := by linarith [threshold_lt P, P.cm_pos]
    have : P.cm / (P.pf - P.c - δ) < 1 := (div_lt_one hd).mpr (by linarith [threshold_lt P])
    linarith
  · have h_eq := (((lemma_1 P hμ hδ).2 hge).1 x q).mp hopt
    rw [h_eq.1]
    have : (P.cm + P.c) / P.pf < 1 := (div_lt_one hpf).mpr (by linarith [P.c_add_cm_lt_pf])
    linarith

lemma cdf_q_pos_of_qrOptimal_lt (P : Params) {μ : Measure ℝ} {a b δ x q : ℝ}
    (hμ : IsMarketLaw μ a b) (hδ : 0 < δ) (hlt : δ < threshold P) (hopt : IsQROptimal P μ δ x q) :
    0 < cdf μ (q / (1 - P.pf)) := by
  have h_eq := (((lemma_1 P hμ hδ).1 hlt).1 x q).mp hopt
  rw [h_eq.2]
  have hd : 0 < P.c + δ := by linarith [P.c_nonneg]
  have : P.c / (P.c + δ) < 1 := (div_lt_one hd).mpr (by linarith)
  linarith

end WasteNotWantProp2Aux

open WasteNotWantProp2Aux

theorem solution (P : Params) {μ : Measure ℝ} {a b : ℝ} (hμ : IsMarketLaw μ a b) :
    (∃ x q : ℝ, IsBenchmarkOptimal P μ x q) ∧
    (∀ δ : ℝ, 0 < δ → ∃ x q : ℝ, IsQROptimal P μ δ x q) ∧
    (∀ δ xQ qQ xB qB : ℝ, 0 < δ → IsQROptimal P μ δ xQ qQ → IsBenchmarkOptimal P μ xB qB →
      deadstockGoods P μ qQ ≤ deadstockGoods P μ qB ∧
      deadstockFabricBenchmark xB qB ≤ deadstockFabricQR P μ δ xQ qQ ∧
      deadstockFabricBenchmark xB qB + deadstockGoods P μ qB ≤
        deadstockFabricQR P μ δ xQ qQ + deadstockGoods P μ qQ) ∧
    (∀ δ₁ δ₂ x₁ q₁ x₂ q₂ : ℝ, 0 < δ₁ → δ₁ ≤ δ₂ →
      IsQROptimal P μ δ₁ x₁ q₁ → IsQROptimal P μ δ₂ x₂ q₂ →
      deadstockGoods P μ q₁ ≤ deadstockGoods P μ q₂ ∧
      deadstockFabricQR P μ δ₂ x₂ q₂ ≤ deadstockFabricQR P μ δ₁ x₁ q₁ ∧
      deadstockFabricQR P μ δ₂ x₂ q₂ + deadstockGoods P μ q₂ ≤
        deadstockFabricQR P μ δ₁ x₁ q₁ + deadstockGoods P μ q₁ ∧
      (δ₁ < δ₂ → δ₁ < threshold P →
        deadstockGoods P μ q₁ < deadstockGoods P μ q₂ ∧
        deadstockFabricQR P μ δ₂ x₂ q₂ < deadstockFabricQR P μ δ₁ x₁ q₁ ∧
        deadstockFabricQR P μ δ₂ x₂ q₂ + deadstockGoods P μ q₂ <
          deadstockFabricQR P μ δ₁ x₁ q₁ + deadstockGoods P μ q₁)) := by
  refine ⟨(benchmark_optimal P hμ).2, ?_, ?_, ?_⟩
  · intro δ hδ
    rcases lt_or_ge δ (threshold P) with hlt | hge
    · exact ((lemma_1 P hμ hδ).1 hlt).2.1
    · exact ((lemma_1 P hμ hδ).2 hge).2.1
  · intro δ xQ qQ xB qB hδ hQR hB
    have hB_eq := ((benchmark_optimal P hμ).1 xB qB).mp hB
    have hcomp := (proposition_1 P hμ).1 δ xQ qQ xB qB hδ hQR hB
    have hfabB : deadstockFabricBenchmark xB qB = 0 := by
      unfold deadstockFabricBenchmark
      rw [hB_eq.2, sub_self, max_self]
    have hfabQ := deadstockFabricQR_eq_sub P hμ hδ hQR
    have h1 : deadstockGoods P μ qQ ≤ deadstockGoods P μ qB :=
      deadstockGoods_mono P hμ hcomp.2
    have h2 : 0 ≤ deadstockGoods P μ xQ - deadstockGoods P μ qQ :=
      sub_nonneg.mpr (deadstockGoods_mono P hμ hQR.1.2)
    have h3 : deadstockGoods P μ xB ≤ deadstockGoods P μ xQ :=
      deadstockGoods_mono P hμ hcomp.1
    rw [hfabB, hfabQ]
    refine ⟨h1, h2, ?_⟩
    rw [← hB_eq.2]
    linarith
  · intro δ₁ δ₂ x₁ q₁ x₂ q₂ hδ₁ hδ₁₂ hQR₁ hQR₂
    have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ₁₂
    have hmono := (proposition_1 P hμ).2 δ₁ δ₂ x₁ q₁ x₂ q₂ hδ₁ hδ₁₂ hQR₁ hQR₂
    have hfab1 := deadstockFabricQR_eq_sub P hμ hδ₁ hQR₁
    have hfab2 := deadstockFabricQR_eq_sub P hμ hδ₂ hQR₂
    have hq_le : deadstockGoods P μ q₁ ≤ deadstockGoods P μ q₂ :=
      deadstockGoods_mono P hμ hmono.2.1
    have hx_le : deadstockGoods P μ x₂ ≤ deadstockGoods P μ x₁ :=
      deadstockGoods_mono P hμ hmono.1
    rw [hfab1, hfab2]
    refine ⟨hq_le, by linarith, by linarith, ?_⟩
    intro hlt hth
    have hstrict := hmono.2.2 hlt hth
    have hq_lt : deadstockGoods P μ q₁ < deadstockGoods P μ q₂ :=
      deadstockGoods_strictMono P hμ hstrict.2 (cdf_q_pos_of_qrOptimal_lt P hμ hδ₁ hth hQR₁)
    have hx_lt : deadstockGoods P μ x₂ < deadstockGoods P μ x₁ :=
      deadstockGoods_strictMono P hμ hstrict.1 (cdf_x_pos_of_qrOptimal P hμ hδ₂ hQR₂)
    exact ⟨hq_lt, by linarith, by linarith⟩
