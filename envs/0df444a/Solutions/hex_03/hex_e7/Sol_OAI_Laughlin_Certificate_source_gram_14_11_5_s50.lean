-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_gram_14_11_5_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T05:41:01.816645+00:00
-- url     : https://prove2.me/submissions/56cd4771-9594-40ea-b5ec-013a970a925d

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Theorems.hex_7b.hex_0a.Thm_OAI_Laughlin_Certificate_source_gram_14_5_11_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_14_11_5_s50_oai : Z 14 11 5 = (0 : ℚ) := by
  rw [Z_symm]
  exact source_gram_14_5_11_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.source_gram_14_11_5_s50_oai := @OAI.Laughlin.Certificate.source_gram_14_11_5_s50_oai
