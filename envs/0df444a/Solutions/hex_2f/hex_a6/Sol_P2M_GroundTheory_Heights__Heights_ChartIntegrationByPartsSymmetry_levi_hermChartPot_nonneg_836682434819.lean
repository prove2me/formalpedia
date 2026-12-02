-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_levi_hermChartPot_nonneg_836682434819
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:24:08.375722+00:00
-- url     : https://prove2.me/submissions/c4e4471c-57e3-4bc4-9cad-398835e0d01a

import Mathlib
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_c7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartCutoffEnergy
import Definitions.hex_de.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergyCocycle
import Definitions.hex_fc.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergySwap
import Definitions.hex_d7.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartCutoffParts
import Theorems.hex_5a.hex_80.Thm_P2M_GroundTheory_Heights__Heights_ChartIntegrationByPartsSymmetry_levi_eq_re_5c0d10ff2de2
import Theorems.hex_02.hex_49.Thm_P2M_GroundTheory_Heights__Heights_ChartDensityIntegrable_proof_2baed358c155
import Theorems.hex_d0.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyCocycle_proof_c9382dadf325
import Theorems.hex_0a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyIntegrable_proof_f2d9bd090bb6
import Theorems.hex_b8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergySwapInvariant_proof_c5eda242b263
import Theorems.hex_f1.hex_96.Thm_P2M_GroundTheory_Heights__Heights_ChartHessCompare_proof_f24bf8ab28d5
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
variable {e : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
theorem _root_.solution {M : Matrix (Fin (e + 1)) (Fin (e + 1)) ℂ} (hM : M.PosDef) (z ξ : Fin e → ℂ) :
    0 ≤ levi (hermChartPot M) z ξ := by
  obtain ⟨C, hC⟩ := ChartHessCompare.proof HermFormCompare.proof e M M hM hM
  have hp : (hessC (hermChartPot M) z).PosSemidef := (hC z).1.posSemidef
  rw [levi_eq_re]
  exact (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (star ξ))).1
end GroundTheory.Heights₂.Heights.ChartIntegrationByPartsSymmetry
