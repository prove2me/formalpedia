-- Prove2me | Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:42:12.948452+00:00
-- url     : https://prove2.me/theorems/998709e2-0b39-57dc-9e76-7fa190403fb4
-- title:
--   Log Ratio
-- statement:
--   Definitions and structural lemmas for Log Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogRatio.lean

import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.Mix
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def mixWord {n : ℕ} (a a₀ A' : HermLine ι) (k i : ℕ) : Fin n → HermLine ι :=
  fun j => if (j : ℕ) < i then a else if (j : ℕ) + 1 < k then a₀ else A'
open Classical in

def logRatio (a a₀ : HermLine ι) (z : (Σ k, ι k) → ℂ) : ℝ :=
  if ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 then Real.log (a₀.h z) - Real.log (a.h z) else 0
end GlobalTheory.CompanionTheory.Ar.Giv.Mix


