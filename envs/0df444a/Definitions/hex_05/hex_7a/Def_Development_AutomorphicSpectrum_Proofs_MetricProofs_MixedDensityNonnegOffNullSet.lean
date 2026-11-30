-- Prove2me | Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:03:46.489443+00:00
-- url     : https://prove2.me/theorems/057af519-c59b-5329-996c-2d02d5691be7
-- title:
--   Mixed Density Nonneg Off Null Set
-- statement:
--   Definitions and structural lemmas for Mixed Density Nonneg Off Null Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDensityNonnegOffNullSet.lean

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv
namespace MeasOff
abbrev ov {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (U : Set X) (j : Fin A.n) :
    Set (Fin e → ℂ) :=
  (A.chart j).target ∩ (A.chart j).symm ⁻¹' U
section main
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [T2Space X]
end main
end MeasOff
end GlobalTheory.CompanionTheory.Ar.Giv


