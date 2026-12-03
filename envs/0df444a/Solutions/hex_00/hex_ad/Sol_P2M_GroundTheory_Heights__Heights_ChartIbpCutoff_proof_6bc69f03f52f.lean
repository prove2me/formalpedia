-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIbpCutoff_proof_6bc69f03f52f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:33:35.004371+00:00
-- url     : https://prove2.me/submissions/65252cf0-576e-422b-89da-816a2f5bb3a1

import Mathlib
import Definitions.hex_2f.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartIbpSteps
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Definitions.hex_ee.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyIntegrable
import Definitions.hex_0f.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PHermFormCompare
import Definitions.hex_5e.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartIbpCutoff
import Theorems.hex_09.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsCutoff_tendsto_boundary_75481c589ed5
import Theorems.hex_02.hex_49.Thm_P2M_GroundTheory_Heights__Heights_ChartDensityIntegrable_proof_2baed358c155
import Theorems.hex_d0.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyCocycle_proof_c9382dadf325
import Theorems.hex_48.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyIntegrableAlt_pot_sub_bound_9147d7c74cf7
import Theorems.hex_0a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyIntegrable_proof_f2d9bd090bb6
import Theorems.hex_b8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergySwapInvariant_proof_c5eda242b263
import Theorems.hex_f1.hex_96.Thm_P2M_GroundTheory_Heights__Heights_ChartHessCompare_proof_f24bf8ab28d5
import Theorems.hex_dc.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_chartCutoff_0f9401d268fc
import Theorems.hex_3e.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_contDiff_hermChartPot_of_le_98d5bb553b65
import Theorems.hex_7c.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_gradDens_chart_comm_594181c0bc9f
import Theorems.hex_82.hex_62.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_hasCompactSupport_chartCutoff_663e8ce6ba54
import Theorems.hex_5f.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_parts_cutoff_995fbc9a0a58
import Theorems.hex_bb.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HermFormCompare_proof_2b7fad7c2fe0
import Theorems.hex_b8.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Inter_Swap_proof_52864963d80c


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
open ChartIntegrationByPartsCutoff
namespace GroundTheory.Heights₂.Heights
namespace ChartIbpCutoff
theorem _root_.solution (hE : ChartCutoffEnergy.Statement) (hD : ChartDiffEnergy.Statement) :
    ChartIbpCutoff.Statement := by
  intro n A B C D T hA hB hC hD' hT
  set φ : Fin n → (Fin (n + 1) → ℂ) → ℝ := fun i => hermChartPot (T i) with hφdef
  set u : (Fin (n + 1) → ℂ) → ℝ := fun y => hermChartPot A y - hermChartPot B y with hudef
  set w : (Fin (n + 1) → ℂ) → ℝ := fun y => hermChartPot C y - hermChartPot D y with hwdef
  have h3 : ∀ i, ContDiff ℝ 3 (φ i) := fun i => contDiff_hermChartPot_of_le 3 (hT i)
  have hu : ContDiff ℝ 3 u := (contDiff_hermChartPot_of_le 3 hA).sub (contDiff_hermChartPot_of_le 3 hB)
  have hw : ContDiff ℝ 3 w := (contDiff_hermChartPot_of_le 3 hC).sub (contDiff_hermChartPot_of_le 3 hD')
  obtain ⟨Wu, hWu⟩ := ChartEnergyIntegrableAlt.pot_sub_bound HermFormCompare.proof hA hB
  obtain ⟨Ww, hWw⟩ := ChartEnergyIntegrableAlt.pot_sub_bound HermFormCompare.proof hC hD'
  obtain ⟨K, hK⟩ := hE n T hT
  have key : ∀ k : ℕ, (∫ y, chartCutoff k y * (u y * maDensity (Fin.cons w φ) y - w y * maDensity (Fin.cons u φ) y))
      = (∫ y, w y * gradDens φ (chartCutoff k) u y) - ∫ y, u y * gradDens φ (chartCutoff k) w y := by
    intro k
    obtain ⟨i1, -, -, e1⟩ := parts_cutoff h3 (contDiff_chartCutoff k 3) (hasCompactSupport_chartCutoff k) hu hw
    obtain ⟨i2, -, -, e2⟩ := parts_cutoff h3 (contDiff_chartCutoff k 3) (hasCompactSupport_chartCutoff k) hw hu
    have hsplit : ∀ y, chartCutoff k y * (u y * maDensity (Fin.cons w φ) y - w y * maDensity (Fin.cons u φ) y) =
        chartCutoff k y * u y * maDens (Fin.cons w φ) y - chartCutoff k y * w y * maDens (Fin.cons u φ) y :=
      fun y => by change _ = _ * _ * maDensity _ y - _ * _ * maDensity _ y; ring
    simp_rw [hsplit]
    rw [integral_sub i1 i2, e1, e2]
    simp_rw [show ∀ y, gradDens φ w u y = gradDens φ u w y from gradDens_chart_comm hT w u]
    ring
  refine Tendsto.congr (fun k => (key k).symm) ?_
  rw [← sub_zero (0 : ℝ)]
  exact (tendsto_boundary hT hWw (hD n A B T hA hB hT) hK).sub (tendsto_boundary hT hWu (hD n C D T hC hD' hT) hK)
end ChartIbpCutoff
end GroundTheory.Heights₂.Heights
