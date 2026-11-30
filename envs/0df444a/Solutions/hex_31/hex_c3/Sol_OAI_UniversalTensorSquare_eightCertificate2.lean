-- Prove2me | solution 1 for OAI.UniversalTensorSquare.eightCertificate2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-15T21:46:18.71819+00:00
-- url     : https://prove2.me/submissions/30c788f6-558a-4786-b271-87095542a32a

import Mathlib
import Definitions.hex_3a.hex_91.Def_OAIQ259US002
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Theorems.hex_4e.hex_54.Thm_OAI_Saxl_Columns_contractionInteger_compact

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeEight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Eight. -/

section

open Saxl Saxl.Columns
namespace UniversalTensorSquare

lemma eightCertificate2_oai : contractionInteger [4,2,1,1] [4,2,1,1] [2,2,1,1,1,1]
    (Equiv.refl (Fin 8)) eightPlaceB2 eightPlaceT2 eightFlag2 = -2 := by
  unfold eightFlag2
  simp_rw [← List.mem_toFinset]
  erw [contractionInteger_compact]
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.eightCertificate2_oai := @OAI.UniversalTensorSquare.eightCertificate2_oai
