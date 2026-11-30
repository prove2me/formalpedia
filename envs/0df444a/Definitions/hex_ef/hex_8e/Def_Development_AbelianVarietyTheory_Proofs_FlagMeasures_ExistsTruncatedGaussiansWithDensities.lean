-- Prove2me | Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:08:21.793873+00:00
-- url     : https://prove2.me/theorems/ef8e68bd-b5f0-5209-a237-d1c14aacabdd
-- title:
--   Exists Truncated Gaussians With Densities
-- statement:
--   Definitions and structural lemmas for Exists Truncated Gaussians With Densities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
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
namespace GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
def prodFun (g : ℝ → ℝ) {n : ℕ} (y : Fin n → ℂ) : ℝ := ∏ i, g (‖y i‖ ^ 2)
def dens (g : ℝ → ℝ) {n : ℕ} (ε : Fin (n + 1) → Bool) (t : ℝ) : ℝ :=
  Real.pi * ∫ y : Fin n → ℂ, prodFun g y *
    (Set.Ioi (0 : ℝ)).indicator g (sgn ℝ (ε 0) * (t - qEps (fun i => ε ((0 : Fin (n + 1)).succAbove i)) y))
section
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
end
def cutExp (k : ℕ) (r : ℝ) : ℝ := Real.smoothTransition (k + 1 - r) * Real.exp (-r)
end GlobalTheory.GaussMean.Trunc


