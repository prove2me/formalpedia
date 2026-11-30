-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_gram_22_21_7_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T11:04:14.407537+00:00
-- url     : https://prove2.me/submissions/9a24b9fa-3791-4eb4-9ee2-709d4deedf56

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Theorems.hex_c5.hex_9e.Thm_OAI_Laughlin_Certificate_source_gram_22_7_21_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_Symmetry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem Z_symm (D r s : ℕ) : Z D r s = Z D s r := by
  unfold Z
  congr 1
  apply List.map_congr_left
  intro A hA
  dsimp
  ring

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_22_21_7_s50_oai : Z 22 21 7 = (299360989287360000 : ℚ) := by
  rw [Z_symm]
  exact source_gram_22_7_21_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.source_gram_22_21_7_s50_oai := @OAI.Laughlin.Certificate.source_gram_22_21_7_s50_oai
