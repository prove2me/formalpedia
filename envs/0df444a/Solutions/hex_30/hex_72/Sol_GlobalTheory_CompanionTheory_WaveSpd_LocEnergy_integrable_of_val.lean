-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveSpd.LocEnergy.integrable_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:07:30.714882+00:00
-- url     : https://prove2.me/submissions/cab746aa-3bdc-48e0-8ae4-9ec8cd28622c

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_63.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommuteStatement
import Definitions.hex_4b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupportStatement
import Definitions.hex_aa.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivativeStatement
import Definitions.hex_7a.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensitySmoothStatement
import Definitions.hex_8c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimateStatement
import Definitions.hex_c1.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunction
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CompanionTheory_WaveSpd_val_mem_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.LocEnergy
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
namespace GlobalTheory.CompanionTheory.WaveSpd.LocEnergy
theorem _root_.solution [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n))
    [μ.IsHaarMeasure] {f : Mat n → ℝ} (hf : ContinuousOn f (GLs n)) {K : Set (G n)}
    (hK : IsCompact K) (h : ∀ y : G n, y ∉ K → f y.val = 0) :
    Integrable (fun y : G n => f y.val) μ :=
  (hf.comp_continuous Units.continuous_val val_mem_GLs).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK h)
end GlobalTheory.CompanionTheory.WaveSpd.LocEnergy
