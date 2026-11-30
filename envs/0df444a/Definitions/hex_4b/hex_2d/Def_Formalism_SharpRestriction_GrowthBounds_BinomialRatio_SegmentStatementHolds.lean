-- Prove2me | Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:51:50.138198+00:00
-- url     : https://prove2.me/theorems/4b2d9a52-9ea4-571e-891b-d1614da3bae9
-- title:
--   Segment Statement Holds
-- statement:
--   Definitions and structural lemmas for Segment Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
def oddSet (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Finset (Fin n') :=
  TT.filter (fun s => ¬ Even s.val ∧ 0 < cdist (segStart TT j) s ∧ cdist (segStart TT j) s < segG TT j)
end Formalism.MainNotions.ColumnSystems.Pf


