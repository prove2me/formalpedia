-- Prove2me | Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:10.243112+00:00
-- url     : https://prove2.me/theorems/cbcc3aa5-1dda-5c9b-a1ae-bc2b5b83ed61
-- title:
--   Coord Measure
-- statement:
--   Definitions and structural lemmas for Coord Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordMeasure.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace GlobalTheory.ParabolicCoord
def coordMeasure {G K T : Type} [Group G] [MeasurableSpace G] [Group K] [MeasurableSpace K]
    [CommGroup T] [MeasurableSpace T] (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0)
    (μQ : Measure Q) (μT : Measure T) (μK : Measure K) : Measure G :=
  (μK.prod ((μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞)).prod μQ)).map
    fun p => (p.2.2 : G) * (m p.2.1)⁻¹ * κ p.1
end GlobalTheory.ParabolicCoord


