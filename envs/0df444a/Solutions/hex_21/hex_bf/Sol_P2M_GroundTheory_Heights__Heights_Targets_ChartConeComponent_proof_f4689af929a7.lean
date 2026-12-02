-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ChartConeComponent_proof_f4689af929a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:30:53.230872+00:00
-- url     : https://prove2.me/submissions/1d190f61-0c8d-4876-83ef-2067a0afae0e

import Mathlib
import Definitions.hex_e8.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeComponent
import Definitions.hex_ba.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDivisorComponents
import Definitions.hex_ba.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartConeComponent
import Theorems.hex_81.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartDivisorComponents_chartSection_mem_e9a97097b447
import Theorems.hex_b7.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Targets_chartSection_eq_chartSubst_f181932709c0
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiProjPrime)
open GroundTheory.Heights₂.Heights (segreChartComponents mem_segreChartComponents)
namespace GroundTheory.Heights₂.Heights.Targets
namespace ChartConeComponent
theorem _root_.solution : ChartConeComponent.Statement := by
  intro K _ _ ι _ W m σ i hW W' hW'
  have hmin := mem_segreChartComponents.1 hW'
  have : W'.IsPrime := hmin.1.1
  let φ : MvPolynomial (Σ k, ι k) ℂ →+* MvPolynomial (Fin m) ℂ := chartSubst σ i
  have : (W'.comap φ).IsPrime := Ideal.comap_isPrime φ W'
  have hle : W.map (MvPolynomial.map (Int.castRingHom ℂ)) ≤ W'.comap φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    show φ (MvPolynomial.map (Int.castRingHom ℂ) f) ∈ W'
    have h := ChartDivisorComponents.chartSection_mem hW.2.1 σ i hf
    rw [chartSection_eq_chartSubst] at h
    exact hmin.1.2 h
  obtain ⟨W'', hW'', hW''le⟩ := Ideal.exists_minimalPrimes_le hle
  exact ⟨W'', hW'', Ideal.map_le_iff_le_comap.2 hW''le⟩
end ChartConeComponent
end GroundTheory.Heights₂.Heights.Targets
