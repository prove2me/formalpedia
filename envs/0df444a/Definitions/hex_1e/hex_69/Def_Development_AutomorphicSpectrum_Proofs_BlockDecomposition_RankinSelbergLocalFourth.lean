-- Prove2me | Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:28.460246+00:00
-- url     : https://prove2.me/theorems/1e690aa5-f541-59f3-8499-eb7d7e434240
-- title:
--   Rankin Selberg Local Fourth
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Local Fourth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open scoped Classical in

def ePow (a : ℝ) (t : F) : ℝ≥0∞ := if t = 0 then 0 else ENNReal.ofReal ((modulus t : ℝ) ^ a)
section Meas
variable [MeasurableSpace F] [BorelSpace F]
def Jint (μ : Measure F) (a : ℝ) (n : ℤ) (u₁ u₃ : F) : ℝ≥0∞ :=
  ∫⁻ y₁ in (valBall F n : Set F), ∫⁻ y₃ in (valBall F n : Set F), ePow a (u₁ * y₃ - u₃ * y₁) ∂μ ∂μ
def Kc (σ : ℝ) (q : (F × F) × (F × F)) : ℝ≥0∞ :=
  ePow (σ - 1) q.1.1 * ePow (σ - 1) q.2.1 * ePow (-σ) (q.1.1 * q.2.2 - q.2.1 * q.1.2)
end Meas
section Meas2
variable [MeasurableSpace F] [BorelSpace F]
end Meas2
end GlobalTheory.CompanionTheory.RankinKernel


