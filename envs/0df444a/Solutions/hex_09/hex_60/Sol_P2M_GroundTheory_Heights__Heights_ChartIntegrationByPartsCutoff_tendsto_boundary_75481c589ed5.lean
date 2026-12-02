-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsCutoff_tendsto_boundary_75481c589ed5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:31:18.564825+00:00
-- url     : https://prove2.me/submissions/6527b607-6c88-4518-b3aa-1743b11c5953

import Mathlib
import Definitions.hex_2f.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartIbpSteps
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Definitions.hex_ee.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyIntegrable
import Definitions.hex_0f.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PHermFormCompare
import Definitions.hex_5e.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartIbpCutoff
import Theorems.hex_cf.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsCutoff_sqrt_mul_sqrt_le_190b910ca07d
import Theorems.hex_33.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsCutoff_measurableSet_outer_6bc779b06f82
import Theorems.hex_bf.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsCutoff_tendsto_integral_outer_21be53af79a7
import Theorems.hex_ce.hex_da.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_abs_gradDens_chart_le_3efa90400089
import Theorems.hex_dc.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_chartCutoff_0f9401d268fc
import Theorems.hex_3e.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_hermChartPot_of_le_98d5bb553b65
import Theorems.hex_43.hex_39.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_continuous_gradDens_36aac8caa920
import Theorems.hex_ec.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_gradDens_chartCutoff_left_3d92657897c4
import Theorems.hex_0f.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_gradDens_chart_nonneg_cd04ceeade9a
import Theorems.hex_82.hex_62.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_hasCompactSupport_chartCutoff_663e8ce6ba54
import Theorems.hex_c5.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_hasCompactSupport_gradDens_left_c49f34d4969b
import Theorems.hex_4f.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_indicator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open ChartIntegrationByPartsSymmetry
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsCutoff
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsCutoff
theorem _root_.solution {T : Fin n → Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) ℂ} (hT : ∀ i, (T i).PosDef)
    {u w : (Fin (n + 1) → ℂ) → ℝ} {W : ℝ} (hW : ∀ y, ‖w y‖ ≤ W)
    (hE : Integrable (gradDens (fun i => hermChartPot (T i)) u u)) {K : ℝ}
    (hK : ∀ k : ℕ, ∫ y, gradDens (fun i => hermChartPot (T i)) (chartCutoff k) (chartCutoff k) y ≤ K) :
    Tendsto (fun k : ℕ => ∫ y, w y * gradDens (fun i => hermChartPot (T i)) (chartCutoff k) u y) atTop (𝓝 0) := by
  set φ : Fin n → (Fin (n + 1) → ℂ) → ℝ := fun i => hermChartPot (T i) with hφdef
  have h2 : ∀ i, ContDiff ℝ 2 (φ i) := fun i => contDiff_hermChartPot_of_le 2 (hT i)
  have hone : ((1 : ℕ) : WithTop ℕ∞) ≤ 3 := by norm_num
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  set t : ℕ → ℝ := fun k => ∫ y, (outer n k).indicator (gradDens φ u u) y with htdef
  have ht0 : ∀ k, 0 ≤ t k := fun k => integral_nonneg fun y =>
    Set.indicator_nonneg (fun y _ => gradDens_chart_nonneg hT u y) y
  set ε : ℕ → ℝ := fun k => Real.sqrt (t k + 1 / ((k : ℝ) + 1)) with hεdef
  have hεpos : ∀ k, 0 < ε k := fun k => Real.sqrt_pos.mpr (by have := ht0 k; positivity)
  have htε : ∀ k, t k ≤ ε k ^ 2 := fun k => by
    rw [hεdef, Real.sq_sqrt (by have := ht0 k; positivity)]
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hbound : ∀ k, |∫ y, w y * gradDens φ (chartCutoff k) u y| ≤ W * (ε k * (K + 1 / 4)) := by
    intro k
    have hχ3 := contDiff_chartCutoff (D := n + 1) k 3
    have hcc := hasCompactSupport_chartCutoff (D := n + 1) k
    have hiχ : Integrable (gradDens φ (chartCutoff k) (chartCutoff k)) :=
      (continuous_gradDens h2 (hχ3.of_le hone) (hχ3.of_le hone)).integrable_of_hasCompactSupport
        (hasCompactSupport_gradDens_left φ _ hcc)
    have hiO : Integrable ((outer n k).indicator (gradDens φ u u)) := hE.indicator (measurableSet_outer k)
    have hpt : ∀ y, ‖w y * gradDens φ (chartCutoff k) u y‖ ≤
        W * (ε k * gradDens φ (chartCutoff k) (chartCutoff k) y +
          (outer n k).indicator (gradDens φ u u) y / (4 * ε k)) := by
      intro y
      rw [norm_mul]
      have hnn := gradDens_chart_nonneg hT (chartCutoff k) y
      by_cases hy : y ∈ outer n k
      · rw [Set.indicator_of_mem hy]
        have hcs : ‖gradDens φ (chartCutoff k) u y‖ ≤
            ε k * gradDens φ (chartCutoff k) (chartCutoff k) y + gradDens φ u u y / (4 * ε k) :=
          (abs_gradDens_chart_le hT (chartCutoff k) u y).trans
            (sqrt_mul_sqrt_le hnn (gradDens_chart_nonneg hT u y) (hεpos k))
        exact mul_le_mul (hW y) hcs (norm_nonneg _) hW0
      · have hlt : ∑ i, ‖y i‖ ^ 2 < ((k : ℝ) + 1) ^ 2 := by simpa [outer] using hy
        rw [gradDens_chartCutoff_left φ u hlt, Set.indicator_of_notMem hy, norm_zero, mul_zero, zero_div,
          add_zero]
        exact mul_nonneg hW0 (mul_nonneg (hεpos k).le hnn)
    have hint : Integrable fun y => W * (ε k * gradDens φ (chartCutoff k) (chartCutoff k) y +
        (outer n k).indicator (gradDens φ u u) y / (4 * ε k)) :=
      ((hiχ.const_mul (ε k)).add (hiO.div_const (4 * ε k))).const_mul W
    have h1 := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [integral_const_mul, integral_add (hiχ.const_mul _) (hiO.div_const _), integral_const_mul, integral_div]
    refine mul_le_mul_of_nonneg_left ?_ hW0
    have hq : t k / (4 * ε k) ≤ ε k / 4 := by
      rw [div_le_div_iff₀ (by have := hεpos k; positivity) (by norm_num)]
      nlinarith [htε k, hεpos k]
    have := mul_le_mul_of_nonneg_left (hK k) (hεpos k).le
    change ε k * _ + t k / (4 * ε k) ≤ _
    nlinarith
  have htt : Tendsto t atTop (𝓝 0) := tendsto_integral_outer hE
  have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := ((htt.add hinv).sqrt)
    simpa [hεdef] using this
  have hB : Tendsto (fun k => W * (ε k * (K + 1 / 4))) atTop (𝓝 0) := by
    simpa using (hε.mul_const (K + 1 / 4)).const_mul W
  exact squeeze_zero_norm (fun k => (hbound k).trans_eq' (Real.norm_eq_abs _)) hB
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsCutoff
