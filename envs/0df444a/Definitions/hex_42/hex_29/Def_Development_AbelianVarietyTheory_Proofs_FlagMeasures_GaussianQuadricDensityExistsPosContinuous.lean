-- Prove2me | Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:02:24.97511+00:00
-- url     : https://prove2.me/theorems/4229fc23-385e-5aec-812e-7b63de21cb07
-- title:
--   Gaussian Quadric Density Exists Pos Continuous
-- statement:
--   Definitions and structural lemmas for Gaussian Quadric Density Exists Pos Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
namespace GlobalTheory.GaussMean.Density
def expAvg (G : ℝ → ℝ) (σ t : ℝ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * G (t - σ * r)
def cdf {n : ℕ} (ε : Fin n → Bool) (t : ℝ) : ℝ := ∫ y in {y : Fin n → ℂ | qEps ε y ≤ t}, gauss y
end GlobalTheory.GaussMean.Density


