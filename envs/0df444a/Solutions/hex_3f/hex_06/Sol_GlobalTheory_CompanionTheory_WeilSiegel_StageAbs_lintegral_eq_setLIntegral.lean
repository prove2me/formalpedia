-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.lintegral_eq_setLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:58.365466+00:00
-- url     : https://prove2.me/submissions/ee4f1738-ad3f-49f7-9c0b-3e6c2593aa37

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
open Set Filter
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (IsFibreFamily)
namespace GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
theorem _root_.solution {V : Type} [MeasurableSpace V] {μ : Measure V} {U : Set V}
    (hU : MeasurableSet U) {φ : V → ℝ≥0∞} (hφ : ∀ v, v ∉ U → φ v = 0) :
    ∫⁻ v, φ v ∂μ = ∫⁻ v in U, φ v ∂μ := by
  rw [← lintegral_indicator hU]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ U
  · rw [indicator_of_mem hv]
  · rw [indicator_of_notMem hv, hφ v hv]
end GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
