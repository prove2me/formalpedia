-- Prove2me | Definitions.hex_5e.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_HausdorffMeasureEuclideanSpaceEqVolume
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_HausdorffMeasureEuclideanSpaceEqVolume
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:31.516297+00:00
-- url     : https://prove2.me/theorems/5ea86472-3adb-512d-952f-7be37c477d49
-- title:
--   Hausdorff Measure Euclidean Space Eq Volume
-- statement:
--   Definitions and structural lemmas for Hausdorff Measure Euclidean Space Eq Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/HausdorffMeasureEuclideanSpaceEqVolume.lean

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_cf.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FrameProjEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MeasureTheory
open scoped ENNReal
noncomputable section
def AreaGraph.LebesgueForm : Prop :=
  ∀ (k m : ℕ) (U : Set (EuclideanSpace ℝ (Fin k)))
    (F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)),
    IsOpen U → ContDiffOn ℝ 1 F U → ∀ A ⊆ U, MeasurableSet A →
      μH[(k : ℝ)] (GroundTheory.Heights₂.Heights.realGraphPt F '' A) =
        ∫⁻ x in A, ENNReal.ofReal (graphDensity F x)
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets


