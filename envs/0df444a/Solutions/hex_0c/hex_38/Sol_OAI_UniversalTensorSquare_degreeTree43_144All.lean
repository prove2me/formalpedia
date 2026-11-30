-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_144All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T00:12:21.360868+00:00
-- url     : https://prove2.me/submissions/5471078d-a1fd-410c-8d83-dbd0255a89b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_c2.hex_a0.Def_OAIQ259US009
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d3.hex_d8.Thm_OAI_UniversalTensorSquare_sg25516
import Theorems.hex_3d.hex_a4.Thm_OAI_UniversalTensorSquare_sg25517
import Theorems.hex_7a.hex_3e.Thm_OAI_UniversalTensorSquare_sg25518
import Theorems.hex_f1.hex_cd.Thm_OAI_UniversalTensorSquare_sg25519
import Theorems.hex_a1.hex_df.Thm_OAI_UniversalTensorSquare_sg25520
import Theorems.hex_80.hex_50.Thm_OAI_UniversalTensorSquare_sg25521
import Theorems.hex_41.hex_96.Thm_OAI_UniversalTensorSquare_sg25522
import Theorems.hex_ac.hex_3b.Thm_OAI_UniversalTensorSquare_sg25523
import Theorems.hex_dd.hex_5d.Thm_OAI_UniversalTensorSquare_sg25524
import Theorems.hex_0e.hex_7b.Thm_OAI_UniversalTensorSquare_sg25525
import Theorems.hex_64.hex_a3.Thm_OAI_UniversalTensorSquare_sg25526
import Theorems.hex_74.hex_92.Thm_OAI_UniversalTensorSquare_sg25527
import Theorems.hex_c7.hex_d4.Thm_OAI_UniversalTensorSquare_sg25528
import Theorems.hex_9a.hex_25.Thm_OAI_UniversalTensorSquare_sg25529
import Theorems.hex_0e.hex_31.Thm_OAI_UniversalTensorSquare_sg25530
import Theorems.hex_41.hex_b5.Thm_OAI_UniversalTensorSquare_sg25532
import Theorems.hex_e4.hex_9e.Thm_OAI_UniversalTensorSquare_sg25533
import Theorems.hex_3e.hex_81.Thm_OAI_UniversalTensorSquare_sg25534
import Theorems.hex_3f.hex_2a.Thm_OAI_UniversalTensorSquare_sg25535
import Theorems.hex_6f.hex_61.Thm_OAI_UniversalTensorSquare_sg25536
import Theorems.hex_93.hex_9a.Thm_OAI_UniversalTensorSquare_sg25537
import Theorems.hex_67.hex_1e.Thm_OAI_UniversalTensorSquare_sg25538
import Theorems.hex_f9.hex_e8.Thm_OAI_UniversalTensorSquare_sg25539
import Theorems.hex_05.hex_c9.Thm_OAI_UniversalTensorSquare_sg25540
import Theorems.hex_9f.hex_0b.Thm_OAI_UniversalTensorSquare_sg25541
import Theorems.hex_19.hex_50.Thm_OAI_UniversalTensorSquare_sg25542
import Theorems.hex_da.hex_c9.Thm_OAI_UniversalTensorSquare_sg25543
import Theorems.hex_bb.hex_0a.Thm_OAI_UniversalTensorSquare_sg25544
import Theorems.hex_8d.hex_73.Thm_OAI_UniversalTensorSquare_sg25545
import Theorems.hex_9d.hex_9b.Thm_OAI_UniversalTensorSquare_sg25546
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_c7.hex_1c.Thm_OAI_UniversalTensorSquare_sg9797

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 62. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg25531 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,4,4,3,3,3,3,2] := by
  exact rowSquare_join (by decide) sg8648 sg9797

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

lemma degreeTree43_144All_oai : degreeTree43_144.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg25531,⟨sg25523,⟨sg25519,⟨sg25517,⟨sg25516,True.intro,True.intro⟩,⟨sg25518,True.intro,True.intro⟩⟩,⟨sg25521,⟨sg25520,True.intro,True.intro⟩,⟨sg25522,True.intro,True.intro⟩⟩⟩,⟨sg25527,⟨sg25525,⟨sg25524,True.intro,True.intro⟩,⟨sg25526,True.intro,True.intro⟩⟩,⟨sg25529,⟨sg25528,True.intro,True.intro⟩,⟨sg25530,True.intro,True.intro⟩⟩⟩⟩,⟨sg25539,⟨sg25535,⟨sg25533,⟨sg25532,True.intro,True.intro⟩,⟨sg25534,True.intro,True.intro⟩⟩,⟨sg25537,⟨sg25536,True.intro,True.intro⟩,⟨sg25538,True.intro,True.intro⟩⟩⟩,⟨sg25543,⟨sg25541,⟨sg25540,True.intro,True.intro⟩,⟨sg25542,True.intro,True.intro⟩⟩,⟨sg25545,⟨sg25544,True.intro,True.intro⟩,⟨sg25546,True.intro,True.intro⟩⟩⟩⟩⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_144All_oai := @OAI.UniversalTensorSquare.degreeTree43_144All_oai
