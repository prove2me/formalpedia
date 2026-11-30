-- Prove2me | solution 1 for OAI.UniversalTensorSquare.sg36878
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-17T13:49:37.719575+00:00
-- url     : https://prove2.me/submissions/b389588b-69c6-40fe-a0fa-db5ba710e545

import Mathlib
import Definitions.hex_e1.hex_05.Def_UniversalTensorSquares
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Theorems.hex_4e.hex_54.Thm_OAI_Saxl_Columns_contractionInteger_compact
import Theorems.hex_de.hex_17.Thm_OAI_Saxl_Columns_polytabloid_placed_expansion
import Theorems.hex_13.hex_92.Thm_OAI_Saxl_intertwiningLiftSubrep_injective
import Theorems.hex_62.hex_5c.Thm_OAI_Saxl_kronecker_pos_of_contraction
import Theorems.hex_96.hex_7b.Thm_OAI_Saxl_orbitAverage_base
import Theorems.hex_c4.hex_00.Thm_OAI_Saxl_saxl_kronecker_pos
import Theorems.hex_31.hex_d6.Thm_OAI_Saxl_specht_sign_transpose_uts
import Theorems.hex_52.hex_d4.Thm_OAI_UniversalTensorSquare_eightCertificate0
import Theorems.hex_1d.hex_4e.Thm_OAI_UniversalTensorSquare_eightCertificate10
import Theorems.hex_31.hex_c3.Thm_OAI_UniversalTensorSquare_eightCertificate2
import Theorems.hex_a0.hex_41.Thm_OAI_UniversalTensorSquare_eightCertificate4
import Theorems.hex_64.hex_ad.Thm_OAI_UniversalTensorSquare_eightCertificate5
import Theorems.hex_46.hex_2c.Thm_OAI_UniversalTensorSquare_eightCertificate7
import Theorems.hex_89.hex_68.Thm_OAI_UniversalTensorSquare_eightCertificate8
import Theorems.hex_b9.hex_b6.Thm_OAI_UniversalTensorSquare_eight_kronecker_pos
import Theorems.hex_b0.hex_81.Thm_OAI_UniversalTensorSquare_eight_positive0
import Theorems.hex_e1.hex_af.Thm_OAI_UniversalTensorSquare_eight_positive1
import Theorems.hex_09.hex_99.Thm_OAI_UniversalTensorSquare_eight_positive10
import Theorems.hex_0a.hex_f5.Thm_OAI_UniversalTensorSquare_eight_positive11
import Theorems.hex_2e.hex_f2.Thm_OAI_UniversalTensorSquare_eight_positive2
import Theorems.hex_2f.hex_ae.Thm_OAI_UniversalTensorSquare_eight_positive3
import Theorems.hex_53.hex_82.Thm_OAI_UniversalTensorSquare_eight_positive4
import Theorems.hex_61.hex_d8.Thm_OAI_UniversalTensorSquare_eight_positive5
import Theorems.hex_6a.hex_d8.Thm_OAI_UniversalTensorSquare_eight_positive6
import Theorems.hex_00.hex_18.Thm_OAI_UniversalTensorSquare_eight_positive7
import Theorems.hex_30.hex_ee.Thm_OAI_UniversalTensorSquare_eight_positive8
import Theorems.hex_62.hex_a3.Thm_OAI_UniversalTensorSquare_eight_positive9
import Theorems.hex_08.hex_fa.Thm_OAI_UniversalTensorSquare_eq_diagramOfCols
import Theorems.hex_2c.hex_a0.Thm_OAI_UniversalTensorSquare_kronecker_pos_transpose
import Theorems.hex_7f.hex_6b.Thm_OAI_UniversalTensorSquare_rowDiagram_eq
import Theorems.hex_a8.hex_16.Thm_OAI_UniversalTensorSquare_rowLens_mem_partitionLists
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_35.hex_48.Thm_OAI_UniversalTensorSquare_sg2251
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupLocalLeaves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Local Leaves. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg76 : RowSquare [3,2,1] [2,2,1,1] := by
  have he : rowDiagram [3,2,1] = (staircase 3) := by
    rw [rowDiagram_eq _ (by decide)]
    apply YoungDiagram.ext
    decide
  change SquareOccurs (rowDiagram [3,2,1]) (rowDiagram [2,2,1,1])
  have hh : SquareOccurs (staircase 3) (rowDiagram [2,2,1,1]) :=
    ⟨6,canonicalTableau _ (staircase_card 3),canonicalTableau _ (rowDiagram_card [2,2,1,1]),
      saxl_kronecker_pos 3 (by decide) _ (rowDiagram_card [2,2,1,1])⟩
  exact Eq.mpr (congrArg (fun α => SquareOccurs α (rowDiagram [2,2,1,1])) he) hh

lemma sg330 : RowSquare [4,2,1,1] [1,1,1,1,1,1,1,1] := by
  have he : rowDiagram [4,2,1,1] = eightWitness := by
    rw [rowDiagram_eq _ (by decide)]
    apply YoungDiagram.ext
    decide
  change SquareOccurs (rowDiagram [4,2,1,1]) (rowDiagram [1,1,1,1,1,1,1,1])
  have hh : SquareOccurs eightWitness (rowDiagram [1,1,1,1,1,1,1,1]) :=
    ⟨8,canonicalTableau _ eightWitness_card,canonicalTableau _ (rowDiagram_card [1,1,1,1,1,1,1,1]),
      eight_kronecker_pos _ (rowDiagram_card [1,1,1,1,1,1,1,1])⟩
  exact Eq.mpr (congrArg (fun α => SquareOccurs α (rowDiagram [1,1,1,1,1,1,1,1])) he) hh

end UniversalTensorSquare
end
end

end OAI
end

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

lemma sg197 : RowSquare [4,2,1] [3,2,1,1] := by
  exact rowSquare_join (by decide) sg0 sg76

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 4. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2312 : RowSquare [7,3,2,1] [3,2,2,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg33 sg330

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 5. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg2879 : RowSquare [8,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  exact rowSquare_join (by decide) sg0 sg2251

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 6. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg3014 : RowSquare [8,3,2,1] [4,3,2,2,1,1,1] := by
  exact rowSquare_join (by decide) sg178 sg197

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 10. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg4777 : RowSquare [5,4,2,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,1] := by
  exact rowSquare_join (by decide) sg330 sg586

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes33
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 33. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg13788 : RowSquare [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,5,4,4,2,2,2,1] := by
  exact rowSquare_join (by decide) sg2312 sg3014

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes42
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 42. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg17442 : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,6,5,5,2,2,2,1] := by
  exact rowSquare_join (by decide) sg13 sg13788

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes49
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 49. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg20503 : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [4,3,3,3,3,3,3,3,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg2879 sg4777

end UniversalTensorSquare
end
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Semigroup_SemigroupNodes90
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Semigroup Nodes 90. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma sg36878_oai : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,5,5,5,4,2,1,1,1,1] := by
  exact rowSquare_join (by decide) sg20503 sg17442

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.sg36878_oai := @OAI.UniversalTensorSquare.sg36878_oai
