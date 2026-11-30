-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_127All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:45:09.491817+00:00
-- url     : https://prove2.me/submissions/ccdc27fe-191c-416d-b5b0-5669aca922d3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_21.hex_f1.Thm_OAI_UniversalTensorSquare_sg25290
import Theorems.hex_59.hex_db.Thm_OAI_UniversalTensorSquare_sg25291
import Theorems.hex_9f.hex_a3.Thm_OAI_UniversalTensorSquare_sg25292
import Theorems.hex_f4.hex_cd.Thm_OAI_UniversalTensorSquare_sg25293
import Theorems.hex_07.hex_0c.Thm_OAI_UniversalTensorSquare_sg25294
import Theorems.hex_5a.hex_02.Thm_OAI_UniversalTensorSquare_sg25295
import Theorems.hex_33.hex_a7.Thm_OAI_UniversalTensorSquare_sg25296
import Theorems.hex_a5.hex_6d.Thm_OAI_UniversalTensorSquare_sg25297
import Theorems.hex_4d.hex_91.Thm_OAI_UniversalTensorSquare_sg25298
import Theorems.hex_ea.hex_6d.Thm_OAI_UniversalTensorSquare_sg25299
import Theorems.hex_18.hex_f5.Thm_OAI_UniversalTensorSquare_sg25301
import Theorems.hex_33.hex_fc.Thm_OAI_UniversalTensorSquare_sg25302
import Theorems.hex_4e.hex_97.Thm_OAI_UniversalTensorSquare_sg25303
import Theorems.hex_b5.hex_08.Thm_OAI_UniversalTensorSquare_sg25304
import Theorems.hex_4f.hex_f5.Thm_OAI_UniversalTensorSquare_sg25305
import Theorems.hex_25.hex_2a.Thm_OAI_UniversalTensorSquare_sg25306
import Theorems.hex_27.hex_ca.Thm_OAI_UniversalTensorSquare_sg25307
import Theorems.hex_af.hex_60.Thm_OAI_UniversalTensorSquare_sg25308
import Theorems.hex_7b.hex_55.Thm_OAI_UniversalTensorSquare_sg25309
import Theorems.hex_ac.hex_3b.Thm_OAI_UniversalTensorSquare_sg25310
import Theorems.hex_cd.hex_61.Thm_OAI_UniversalTensorSquare_sg25311
import Theorems.hex_c9.hex_31.Thm_OAI_UniversalTensorSquare_sg25312
import Theorems.hex_09.hex_9e.Thm_OAI_UniversalTensorSquare_sg25313
import Theorems.hex_d9.hex_1f.Thm_OAI_UniversalTensorSquare_sg25314
import Theorems.hex_69.hex_3b.Thm_OAI_UniversalTensorSquare_sg25315
import Theorems.hex_93.hex_7a.Thm_OAI_UniversalTensorSquare_sg25316
import Theorems.hex_cd.hex_d5.Thm_OAI_UniversalTensorSquare_sg25317
import Theorems.hex_7c.hex_a9.Thm_OAI_UniversalTensorSquare_sg25318
import Theorems.hex_e0.hex_a1.Thm_OAI_UniversalTensorSquare_sg25319
import Theorems.hex_7a.hex_63.Thm_OAI_UniversalTensorSquare_sg25320
import Theorems.hex_11.hex_47.Thm_OAI_UniversalTensorSquare_sg537
import Theorems.hex_d9.hex_a2.Thm_OAI_UniversalTensorSquare_sg9759

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 20. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg8652 : RowSquare [6,5,2,2,1,1,1,1,1,1] [3,3,3,3,2,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg537 sg1754

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes61
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 61. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg25300 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,7,3,2,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8652 sg9759

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 43. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree43_127All_oai : degreeTree43_127.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25305,⟨sg25297,⟨sg25293,⟨sg25291,⟨sg25290,True.intro,True.intro⟩,⟨sg25292,True.intro,True.intro⟩⟩,⟨sg25295,⟨sg25294,True.intro,True.intro⟩,⟨sg25296,True.intro,True.intro⟩⟩⟩,⟨sg25301,⟨sg25299,⟨sg25298,True.intro,True.intro⟩,⟨sg25300,True.intro,True.intro⟩⟩,⟨sg25303,⟨sg25302,True.intro,True.intro⟩,⟨sg25304,True.intro,True.intro⟩⟩⟩⟩,⟨sg25313,⟨sg25309,⟨sg25307,⟨sg25306,True.intro,True.intro⟩,⟨sg25308,True.intro,True.intro⟩⟩,⟨sg25311,⟨sg25310,True.intro,True.intro⟩,⟨sg25312,True.intro,True.intro⟩⟩⟩,⟨sg25317,⟨sg25315,⟨sg25314,True.intro,True.intro⟩,⟨sg25316,True.intro,True.intro⟩⟩,⟨sg25319,⟨sg25318,True.intro,True.intro⟩,⟨sg25320,True.intro,True.intro⟩⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_127All_oai := @OAI.UniversalTensorSquare.degreeTree43_127All_oai
