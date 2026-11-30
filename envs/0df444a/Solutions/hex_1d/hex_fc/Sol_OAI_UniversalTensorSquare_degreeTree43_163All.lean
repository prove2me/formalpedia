-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_163All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T00:15:15.213616+00:00
-- url     : https://prove2.me/submissions/9df5be56-a70c-47e6-aa15-bae3d9e3be4d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d1.hex_63.Thm_OAI_UniversalTensorSquare_sg25741
import Theorems.hex_6c.hex_07.Thm_OAI_UniversalTensorSquare_sg25742
import Theorems.hex_87.hex_34.Thm_OAI_UniversalTensorSquare_sg25743
import Theorems.hex_f1.hex_ae.Thm_OAI_UniversalTensorSquare_sg25744
import Theorems.hex_46.hex_61.Thm_OAI_UniversalTensorSquare_sg25745
import Theorems.hex_a7.hex_0e.Thm_OAI_UniversalTensorSquare_sg25746
import Theorems.hex_e1.hex_b9.Thm_OAI_UniversalTensorSquare_sg25747
import Theorems.hex_63.hex_2f.Thm_OAI_UniversalTensorSquare_sg25748
import Theorems.hex_26.hex_2f.Thm_OAI_UniversalTensorSquare_sg25749
import Theorems.hex_c2.hex_1a.Thm_OAI_UniversalTensorSquare_sg25750
import Theorems.hex_5a.hex_76.Thm_OAI_UniversalTensorSquare_sg25751
import Theorems.hex_88.hex_f7.Thm_OAI_UniversalTensorSquare_sg25752
import Theorems.hex_fc.hex_f8.Thm_OAI_UniversalTensorSquare_sg25753
import Theorems.hex_8e.hex_b9.Thm_OAI_UniversalTensorSquare_sg25754
import Theorems.hex_ed.hex_3d.Thm_OAI_UniversalTensorSquare_sg25756
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_f4.hex_6b.Thm_OAI_UniversalTensorSquare_sg9827

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes63
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 63. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg25755 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,4,3,3,3,2,2] := by
  exact rowSquare_join (by decide) sg8648 sg9827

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

lemma degreeTree43_163All_oai : degreeTree43_163.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25749,⟨sg25745,⟨sg25743,⟨sg25742,⟨sg25741,True.intro,True.intro⟩,True.intro⟩,⟨sg25744,True.intro,True.intro⟩⟩,⟨sg25747,⟨sg25746,True.intro,True.intro⟩,⟨sg25748,True.intro,True.intro⟩⟩⟩,⟨sg25753,⟨sg25751,⟨sg25750,True.intro,True.intro⟩,⟨sg25752,True.intro,True.intro⟩⟩,⟨sg25755,⟨sg25754,True.intro,True.intro⟩,⟨sg25756,True.intro,True.intro⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_163All_oai := @OAI.UniversalTensorSquare.degreeTree43_163All_oai
