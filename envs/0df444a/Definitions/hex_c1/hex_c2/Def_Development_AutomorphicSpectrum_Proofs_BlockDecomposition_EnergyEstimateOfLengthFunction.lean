-- Prove2me | Definitions.hex_c1.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:03:34.479033+00:00
-- url     : https://prove2.me/theorems/c1c21620-694e-56dd-8254-7fdc4a79105f
-- title:
--   Energy Estimate Of Length Function
-- statement:
--   Definitions and structural lemmas for Energy Estimate Of Length Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyEstimateOfLengthFunction.lean

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_63.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommuteStatement
import Definitions.hex_4b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupportStatement
import Definitions.hex_aa.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivativeStatement
import Definitions.hex_7a.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensitySmoothStatement
import Definitions.hex_8c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimateStatement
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
namespace GlobalTheory.CompanionTheory.WaveSpd.LocEnergy
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def cw (ℓ : Mat n → ℝ) (χ : ℝ → ℝ) (C r s : ℝ) (y : Mat n) : ℝ := χ (ℓ y + C * s - r)
end GlobalTheory.CompanionTheory.WaveSpd.LocEnergy


