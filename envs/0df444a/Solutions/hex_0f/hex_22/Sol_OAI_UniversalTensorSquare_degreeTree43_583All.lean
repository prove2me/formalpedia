-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeTree43_583All
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-18T00:09:34.654733+00:00
-- url     : https://prove2.me/submissions/5d98b88b-f71e-4db7-b1b3-607168301102

import Mathlib
import Definitions.hex_b3.hex_02.Def_OAIQ259US006
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Definitions.hex_05.hex_6b.Def_OAIQ259US010
import Definitions.hex_b0.hex_f9.Def_OAIQ259US012
import Theorems.hex_a5.hex_88.Thm_OAI_UniversalTensorSquare_degreeTree43_582All
import Theorems.hex_fc.hex_ad.Thm_OAI_UniversalTensorSquare_rowSquare_compact
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754
import Theorems.hex_85.hex_20.Thm_OAI_UniversalTensorSquare_sg21139
import Theorems.hex_31.hex_37.Thm_OAI_UniversalTensorSquare_sg31098
import Theorems.hex_eb.hex_d2.Thm_OAI_UniversalTensorSquare_sg31100
import Theorems.hex_e9.hex_5c.Thm_OAI_UniversalTensorSquare_sg31101
import Theorems.hex_ab.hex_9d.Thm_OAI_UniversalTensorSquare_sg31102
import Theorems.hex_80.hex_d7.Thm_OAI_UniversalTensorSquare_sg31103
import Theorems.hex_c4.hex_1d.Thm_OAI_UniversalTensorSquare_sg31104
import Theorems.hex_c3.hex_16.Thm_OAI_UniversalTensorSquare_sg31105
import Theorems.hex_87.hex_dc.Thm_OAI_UniversalTensorSquare_sg31106
import Theorems.hex_89.hex_b0.Thm_OAI_UniversalTensorSquare_sg31109
import Theorems.hex_e4.hex_1e.Thm_OAI_UniversalTensorSquare_sg31110
import Theorems.hex_ea.hex_f8.Thm_OAI_UniversalTensorSquare_sg31111
import Theorems.hex_bc.hex_06.Thm_OAI_UniversalTensorSquare_sg31112
import Theorems.hex_99.hex_59.Thm_OAI_UniversalTensorSquare_sg31113
import Theorems.hex_96.hex_a1.Thm_OAI_UniversalTensorSquare_sg31114
import Theorems.hex_5e.hex_7e.Thm_OAI_UniversalTensorSquare_sg31115
import Theorems.hex_63.hex_55.Thm_OAI_UniversalTensorSquare_sg31117
import Theorems.hex_81.hex_e5.Thm_OAI_UniversalTensorSquare_sg31118
import Theorems.hex_82.hex_47.Thm_OAI_UniversalTensorSquare_sg31119
import Theorems.hex_06.hex_5d.Thm_OAI_UniversalTensorSquare_sg31120
import Theorems.hex_e3.hex_17.Thm_OAI_UniversalTensorSquare_sg31121
import Theorems.hex_77.hex_d7.Thm_OAI_UniversalTensorSquare_sg31122
import Theorems.hex_48.hex_97.Thm_OAI_UniversalTensorSquare_sg31123
import Theorems.hex_e9.hex_3c.Thm_OAI_UniversalTensorSquare_sg31124
import Theorems.hex_93.hex_21.Thm_OAI_UniversalTensorSquare_sg31125
import Theorems.hex_56.hex_0b.Thm_OAI_UniversalTensorSquare_sg31126
import Theorems.hex_32.hex_e2.Thm_OAI_UniversalTensorSquare_sg31127
import Theorems.hex_b4.hex_15.Thm_OAI_UniversalTensorSquare_sg31128
import Theorems.hex_c6.hex_8b.Thm_OAI_UniversalTensorSquare_sg31129
import Theorems.hex_82.hex_af.Thm_OAI_UniversalTensorSquare_sg313
import Theorems.hex_60.hex_4c.Thm_OAI_UniversalTensorSquare_sg372
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89
import Theorems.hex_b5.hex_c8.Thm_OAI_UniversalTensorSquare_sg958

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLeaves2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Leaves 2. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sgCert319 : solveCompact 8 (.full [4,2,2]) (.full [4,1,1,1,1]) (.full [4,1,1,1,1])
    (certificateEdges [4,1,1,1,1] [4,1,1,1,1] [4,2,2] (Equiv.refl (Fin 8)) sgB319 sgT319) sgFlag319 = -2 := by
  decide +kernel

lemma sg319 : RowSquare [4,1,1,1,1] [3,3,1,1] := by
  apply rowSquare_compact (n := 8) (cs := [4,1,1,1,1]) (ts := [4,2,2])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl sgB319 sgT319 sgFlag319
  change solveCompact 8 (.full [4,2,2]) (.full [4,1,1,1,1]) (.full [4,1,1,1,1])
    (certificateEdges [4,1,1,1,1] [4,1,1,1,1] [4,2,2] (Equiv.refl (Fin 8)) sgB319 sgT319) sgFlag319 ≠ 0
  rw [sgCert319]
  norm_num

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 1. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg1110 : RowSquare [7,2,1] [4,4,2] := by
  exact rowSquare_join (by decide) sg17 sg89

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 3. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg1787 : RowSquare [6,3,1,1,1] [4,4,2,2] := by
  exact rowSquare_join (by decide) sg13 sg319

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 11. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg5083 : RowSquare [4,3,2,1,1,1,1,1,1,1,1,1] [6,6,4,1,1] := by
  exact rowSquare_join (by decide) sg372 sg1110

lemma sg5084 : RowSquare [4,3,2,1,1,1,1,1,1,1,1,1] [6,6,4,2] := by
  exact rowSquare_join (by decide) sg373 sg1110

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 18. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg7780 : RowSquare [6,5,2,1,1,1,1,1,1,1] [3,3,2,2,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg313 sg1754

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 21. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg9311 : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,6,4,4,2] := by
  exact rowSquare_join (by decide) sg1001 sg1787

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 23. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg9991 : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,7,5,2,1] := by
  exact rowSquare_join (by decide) sg13 sg5083

lemma sg9992 : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,7,5,3] := by
  exact rowSquare_join (by decide) sg13 sg5084

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg8801 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,3,2,2,2,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg0 sg7780

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes76
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 76. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg31099 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,6,4,2,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg8801 sg9311

lemma sg31107 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,7,4,3,2,2,2,2,2] := by
  exact rowSquare_join (by decide) sg8648 sg9991

lemma sg31108 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,7,5,2,2,2,2,2,2] := by
  exact rowSquare_join (by decide) sg8648 sg9992

lemma sg31116 : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,10,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg958 sg21139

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

lemma degreeTree43_581All : degreeTree43_581.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg31113,⟨sg31105,⟨sg31101,⟨sg31099,⟨sg31098,True.intro,True.intro⟩,⟨sg31100,True.intro,True.intro⟩⟩,⟨sg31103,⟨sg31102,True.intro,True.intro⟩,⟨sg31104,True.intro,True.intro⟩⟩⟩,⟨sg31109,⟨sg31107,⟨sg31106,True.intro,True.intro⟩,⟨sg31108,True.intro,True.intro⟩⟩,⟨sg31111,⟨sg31110,True.intro,True.intro⟩,⟨sg31112,True.intro,True.intro⟩⟩⟩⟩,⟨sg31121,⟨sg31117,⟨sg31115,⟨sg31114,True.intro,True.intro⟩,⟨sg31116,True.intro,True.intro⟩⟩,⟨sg31119,⟨sg31118,True.intro,True.intro⟩,⟨sg31120,True.intro,True.intro⟩⟩⟩,⟨sg31125,⟨sg31123,⟨sg31122,True.intro,True.intro⟩,⟨sg31124,True.intro,True.intro⟩⟩,⟨sg31127,⟨sg31126,True.intro,True.intro⟩,⟨sg31128,True.intro,True.intro⟩⟩⟩⟩⟩

lemma degreeTree43_583All_oai : degreeTree43_583.All (RowSquare [12,10,4,3,2,2,2,2,2,2,1,1]) := by
  exact ⟨sg31129,degreeTree43_581All,degreeTree43_582All⟩

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeTree43_583All_oai := @OAI.UniversalTensorSquare.degreeTree43_583All_oai
