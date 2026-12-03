-- Prove2me | solution 1 for P2M_smith_diagonal_entries__d3908f09dfa7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:59:09.915883+00:00
-- url     : https://prove2.me/submissions/3195a31e-b765-45db-abc5-0b8265654d74

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_d9.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_ExistsMoveRow
import Definitions.hex_23.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SmithMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace smith_diagonal_entries
theorem _root_.solution.{u} : PI.SmithDiag.{u} := by
  intro R _ _ _ n A
  obtain ⟨U, V, d, hU, hV, h, -⟩ := smith_normal_form_theory R n A
  exact ⟨U, V, d, hU, hV, h⟩
end smith_diagonal_entries
