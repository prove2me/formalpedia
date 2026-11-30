-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree39_3All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T22:59:48.856533+00:00
-- url     : https://prove2.me/submissions/06833021-600e-4b4d-ac31-0c4620fd2d7c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_0b.hex_7c.Def_OAIQ259US008
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_2a.hex_36.Thm_OAI_UniversalTensorSquare_sg21730
import Theorems.hex_81.hex_9f.Thm_OAI_UniversalTensorSquare_sg21731
import Theorems.hex_09.hex_6f.Thm_OAI_UniversalTensorSquare_sg21732
import Theorems.hex_c2.hex_fe.Thm_OAI_UniversalTensorSquare_sg21733
import Theorems.hex_e9.hex_3a.Thm_OAI_UniversalTensorSquare_sg21734
import Theorems.hex_89.hex_a6.Thm_OAI_UniversalTensorSquare_sg21735
import Theorems.hex_e8.hex_b9.Thm_OAI_UniversalTensorSquare_sg21736
import Theorems.hex_66.hex_15.Thm_OAI_UniversalTensorSquare_sg21737
import Theorems.hex_5b.hex_8d.Thm_OAI_UniversalTensorSquare_sg21738
import Theorems.hex_11.hex_cd.Thm_OAI_UniversalTensorSquare_sg21739
import Theorems.hex_b6.hex_3a.Thm_OAI_UniversalTensorSquare_sg21740
import Theorems.hex_6b.hex_6f.Thm_OAI_UniversalTensorSquare_sg21741
import Theorems.hex_4b.hex_7c.Thm_OAI_UniversalTensorSquare_sg21742
import Theorems.hex_d1.hex_f3.Thm_OAI_UniversalTensorSquare_sg21743
import Theorems.hex_d5.hex_7d.Thm_OAI_UniversalTensorSquare_sg21744
import Theorems.hex_0d.hex_93.Thm_OAI_UniversalTensorSquare_sg21745
import Theorems.hex_82.hex_e9.Thm_OAI_UniversalTensorSquare_sg21746
import Theorems.hex_cb.hex_2d.Thm_OAI_UniversalTensorSquare_sg21747
import Theorems.hex_af.hex_b3.Thm_OAI_UniversalTensorSquare_sg21748
import Theorems.hex_45.hex_46.Thm_OAI_UniversalTensorSquare_sg21749
import Theorems.hex_c5.hex_d4.Thm_OAI_UniversalTensorSquare_sg21751
import Theorems.hex_60.hex_9f.Thm_OAI_UniversalTensorSquare_sg21752
import Theorems.hex_73.hex_35.Thm_OAI_UniversalTensorSquare_sg21753
import Theorems.hex_9a.hex_dd.Thm_OAI_UniversalTensorSquare_sg21754
import Theorems.hex_9c.hex_c9.Thm_OAI_UniversalTensorSquare_sg21756
import Theorems.hex_28.hex_27.Thm_OAI_UniversalTensorSquare_sg21757
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_05.hex_e3.Thm_OAI_UniversalTensorSquare_sg6410

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 0. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg370 : RowSquare [5,1,1,1] [2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg0 sg178

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 2. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg1417 : RowSquare [6,3,1,1] [2,2,2,2,1,1,1] := by
  exact rowSquare_join (by decide) sg13 sg178

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 13. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg5892 : RowSquare [4,4,2,2,1,1,1,1,1,1,1] [4,3,3,3,2,2,2] := by
  exact rowSquare_join (by decide) sg370 sg1417

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 15. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg6794 : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [5,3,3,3,2,2,2] := by
  exact rowSquare_join (by decide) sg0 sg5892

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes53
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 53. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg21750 : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,6,4,4,3,1,1] := by
  exact rowSquare_join (by decide) sg6409 sg6794

lemma sg21755 : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,6,5,3,3,1,1] := by
  exact rowSquare_join (by decide) sg6410 sg6794

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeTreeProof39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Tree Proof 39. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Balance Saxl.Columns

lemma degreeTree39_3All_oai : degreeTree39_3.All (RowSquare [11,9,4,3,2,2,2,2,2,1,1]) := by
  exact ⟨sg21744,⟨sg21737,⟨sg21733,⟨sg21731,⟨sg21730,True.intro,True.intro⟩,⟨sg21732,True.intro,True.intro⟩⟩,⟨sg21735,⟨sg21734,True.intro,True.intro⟩,⟨sg21736,True.intro,True.intro⟩⟩⟩,⟨sg21741,⟨sg21739,⟨sg21738,True.intro,True.intro⟩,⟨sg21740,True.intro,True.intro⟩⟩,⟨sg21743,⟨sg21742,True.intro,True.intro⟩,True.intro⟩⟩⟩,⟨sg21751,⟨sg21748,⟨sg21746,⟨sg21745,True.intro,True.intro⟩,⟨sg21747,True.intro,True.intro⟩⟩,⟨sg21750,⟨sg21749,True.intro,True.intro⟩,True.intro⟩⟩,⟨sg21755,⟨sg21753,⟨sg21752,True.intro,True.intro⟩,⟨sg21754,True.intro,True.intro⟩⟩,⟨sg21757,⟨sg21756,True.intro,True.intro⟩,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree39_3All_oai := @OAI.UniversalTensorSquare.degreeTree39_3All_oai
