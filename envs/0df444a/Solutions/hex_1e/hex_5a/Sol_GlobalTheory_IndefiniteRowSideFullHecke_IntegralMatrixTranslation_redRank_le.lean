-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation.redRank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:13.747661+00:00
-- url     : https://prove2.me/submissions/33c3822f-2955-4116-8665-87022832b723

import Mathlib
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IntegralMatrixTranslation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
open Polynomial
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
theorem _root_.solution (O : Type) [CommRing O] [IsLocalRing O] {r n : ℕ} (u₀ : Matrix (Fin r) (Fin n) O) :
    redRank O u₀ ≤ r := by
  simpa [redRank] using Matrix.rank_le_height (u₀.map (IsLocalRing.residue O))
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
