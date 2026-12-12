-- Prove2me | solution 1 for IndepPolyCollapseCore.t3_healing_thresholds_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:12:12.81142+00:00
-- url     : https://prove2.me/submissions/e9062a67-aee7-4201-bc1a-44b679703521

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    isLogConcave (polyBlowupCoclique (polyTkm 3 4) 2) = true ∧
    isLogConcave (polyBlowupCoclique (polyTkm 3 5) 2) = true ∧
    isLogConcave (polyBlowupCoclique (polyTkm 3 6) 2) = false ∧
    isLogConcave (polyBlowupCoclique (polyTkm 3 6) 3) = true :=
  ⟨rfl, rfl, rfl, rfl⟩
