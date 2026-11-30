-- Prove2me | solution 1 for Formalism.MainNotions.Nc_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:15.051404+00:00
-- url     : https://prove2.me/submissions/d3859de9-b078-4997-8f2e-82c71a594b4e

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.D5
namespace Formalism.MainNotions
theorem _root_.solution {D : D7} (L : SizeData₂ D) : 0 ≤ L.Nc := by
  have h : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  unfold SizeData₂.Nc budgetNc rankBudget bSize
  positivity
end Formalism.MainNotions
