-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.comp_repOp_eq_integrated
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:02.261105+00:00
-- url     : https://prove2.me/submissions/2556142a-2412-4e37-b5da-feac9182c6a5

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_OpTrace_IsUnitaryRep_isRepOp
import Theorems.hex_d2.hex_cf.Thm_GroundTheory_Automorphic_UnitaryRep_integrated_ccToL1_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
theorem solution {G Y H K : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {m : Measure G} [IsFiniteMeasureOnCompacts m] [Group Y] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {n : Measure Y} [IsFiniteMeasureOnCompacts n]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : G →* (H →L[ℂ] H)} (hU : IsUnitaryRep π) (ρ : UnitaryRep Y K) (ι : Y → G) (Φ : H →L[ℂ] K)
    (hact : ∀ y v, Φ (π (ι y) v) = ρ y (Φ v)) {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (f₁ : CompactlySupportedContinuousMap Y ℂ)
    (h₁ : ∀ v, ∫ g, f g • Φ (π g v) ∂m = ∫ y, f₁ y • Φ (π (ι y) v) ∂n) :
    Φ ∘L repOp π m f = ρ.integrated n (UnitaryRep.ccToL1 n f₁) ∘L Φ := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := hU.isRepOp (μ := m) hf hfc v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2.2, ← Φ.integral_comp_comm h2.1,
    UnitaryRep.integrated_ccToL1_apply]
  simp only [map_smul]
  rw [h₁]
  exact integral_congr_ae (.of_forall fun x => by simp only [hact])
