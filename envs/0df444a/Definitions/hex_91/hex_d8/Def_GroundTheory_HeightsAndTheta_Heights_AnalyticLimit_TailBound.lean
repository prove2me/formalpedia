-- Prove2me | Definitions.hex_91.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailBound
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:54.322315+00:00
-- url     : https://prove2.me/theorems/91d8ff9c-9f75-5cf5-ba80-5160d172da4b
-- title:
--   Tail Bound
-- statement:
--   Definitions and structural lemmas for Tail Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TailBound.lean

import Mathlib
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
def TailBound.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (F : Family A), (∀ x ∈ F.Yo, Real.exp 1 ≤ F.r x) →
    ∃ CE : ℝ, ∀ (i : Fin D → Fin F.m) (τ : Fin D → ℝ),
      (∀ j, 0 < τ j ∧ (F.sys (i j)).ell₀ ≤ ell (τ j) ∧ errE (F.sys (i j)).C (τ j) ≤ 1) →
      TailLogBound A F.Yo F.r (fun j => (F.sys (i j)).curr (τ j)) CE
section Inhabitants
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (projLineChartData)
end Inhabitants
variable {D : ℕ} {X : Type} [TopologicalSpace X]
end GroundTheory.Heights₂.Heights.AnalyticLimit


