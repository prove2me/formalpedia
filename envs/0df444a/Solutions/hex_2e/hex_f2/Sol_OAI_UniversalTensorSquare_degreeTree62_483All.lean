-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree62_483All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T14:25:55.647785+00:00
-- url     : https://prove2.me/submissions/074d3675-690c-4e25-a8cf-4763a7f582e6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_20.Thm_OAI_UniversalTensorSquare_sg11213
import Theorems.hex_c2.hex_6a.Thm_OAI_UniversalTensorSquare_sg18482
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_47.hex_3d.Thm_OAI_UniversalTensorSquare_sg18912
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_e3.hex_ee.Thm_OAI_UniversalTensorSquare_sg37358
import Theorems.hex_c8.hex_c7.Thm_OAI_UniversalTensorSquare_sg37359
import Theorems.hex_ff.hex_c1.Thm_OAI_UniversalTensorSquare_sg37360
import Theorems.hex_c9.hex_6e.Thm_OAI_UniversalTensorSquare_sg37361
import Theorems.hex_d2.hex_12.Thm_OAI_UniversalTensorSquare_sg37363
import Theorems.hex_bf.hex_29.Thm_OAI_UniversalTensorSquare_sg37364
import Theorems.hex_8a.hex_6d.Thm_OAI_UniversalTensorSquare_sg37366
import Theorems.hex_5f.hex_68.Thm_OAI_UniversalTensorSquare_sg37367
import Theorems.hex_48.hex_c3.Thm_OAI_UniversalTensorSquare_sg37368
import Theorems.hex_bd.hex_20.Thm_OAI_UniversalTensorSquare_sg37369
import Theorems.hex_9c.hex_24.Thm_OAI_UniversalTensorSquare_sg37370
import Theorems.hex_3f.hex_2e.Thm_OAI_UniversalTensorSquare_sg37371
import Theorems.hex_76.hex_29.Thm_OAI_UniversalTensorSquare_sg37372
import Theorems.hex_e7.hex_be.Thm_OAI_UniversalTensorSquare_sg37373
import Theorems.hex_29.hex_32.Thm_OAI_UniversalTensorSquare_sg37374
import Theorems.hex_ce.hex_fd.Thm_OAI_UniversalTensorSquare_sg37375
import Theorems.hex_ae.hex_21.Thm_OAI_UniversalTensorSquare_sg37377
import Theorems.hex_f2.hex_4f.Thm_OAI_UniversalTensorSquare_sg37378

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes48
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 48. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg19886 : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [9,6,6,5,3,1,1] := by
  exact rowSquare_join (by decide) sg271 sg11213

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes92
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 92. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg37362 : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,6,4,4,2,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg18910 sg19886

lemma sg37365 : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,6,4,4,3,2,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg18912 sg19886

lemma sg37376 : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,8,6,5,3,2,2,2,2,1,1] := by
  exact rowSquare_join (by decide) sg20316 sg18482

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 62. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree62_483All_oai : degreeTree62_483.All (RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg37368,⟨sg37363,⟨sg37360,⟨sg37359,⟨sg37358,True.intro,True.intro⟩,True.intro⟩,⟨sg37362,⟨sg37361,True.intro,True.intro⟩,True.intro⟩⟩,⟨sg37366,⟨sg37365,⟨sg37364,True.intro,True.intro⟩,True.intro⟩,⟨sg37367,True.intro,True.intro⟩⟩⟩,⟨sg37374,⟨sg37371,⟨sg37370,⟨sg37369,True.intro,True.intro⟩,True.intro⟩,⟨sg37373,⟨sg37372,True.intro,True.intro⟩,True.intro⟩⟩,⟨sg37377,⟨sg37376,⟨sg37375,True.intro,True.intro⟩,True.intro⟩,⟨sg37378,True.intro,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree62_483All_oai := @OAI.UniversalTensorSquare.degreeTree62_483All_oai
