-- Prove2me | solution 1 for OAI.UniversalTensorSquare.smallSupports13
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T00:28:54.522363+00:00
-- url     : https://prove2.me/submissions/b0b4bd88-fb70-41a5-821b-af1c7d0dba92

import Mathlib
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_95.hex_76.Thm_OAI_UniversalTensorSquare_smallSupport13_0
import Theorems.hex_d7.hex_56.Thm_OAI_UniversalTensorSquare_smallSupport13_1
import Theorems.hex_44.hex_36.Thm_OAI_UniversalTensorSquare_smallSupport13_10
import Theorems.hex_80.hex_2e.Thm_OAI_UniversalTensorSquare_smallSupport13_11
import Theorems.hex_14.hex_3c.Thm_OAI_UniversalTensorSquare_smallSupport13_12
import Theorems.hex_a3.hex_68.Thm_OAI_UniversalTensorSquare_smallSupport13_13
import Theorems.hex_5f.hex_6c.Thm_OAI_UniversalTensorSquare_smallSupport13_14
import Theorems.hex_ea.hex_31.Thm_OAI_UniversalTensorSquare_smallSupport13_15
import Theorems.hex_f9.hex_1c.Thm_OAI_UniversalTensorSquare_smallSupport13_16
import Theorems.hex_f2.hex_8d.Thm_OAI_UniversalTensorSquare_smallSupport13_17
import Theorems.hex_66.hex_f4.Thm_OAI_UniversalTensorSquare_smallSupport13_18
import Theorems.hex_05.hex_78.Thm_OAI_UniversalTensorSquare_smallSupport13_19
import Theorems.hex_f5.hex_5a.Thm_OAI_UniversalTensorSquare_smallSupport13_2
import Theorems.hex_45.hex_86.Thm_OAI_UniversalTensorSquare_smallSupport13_20
import Theorems.hex_40.hex_04.Thm_OAI_UniversalTensorSquare_smallSupport13_21
import Theorems.hex_c4.hex_0a.Thm_OAI_UniversalTensorSquare_smallSupport13_22
import Theorems.hex_8b.hex_e6.Thm_OAI_UniversalTensorSquare_smallSupport13_23
import Theorems.hex_95.hex_00.Thm_OAI_UniversalTensorSquare_smallSupport13_24
import Theorems.hex_28.hex_34.Thm_OAI_UniversalTensorSquare_smallSupport13_25
import Theorems.hex_cc.hex_e5.Thm_OAI_UniversalTensorSquare_smallSupport13_26
import Theorems.hex_3e.hex_37.Thm_OAI_UniversalTensorSquare_smallSupport13_27
import Theorems.hex_50.hex_d1.Thm_OAI_UniversalTensorSquare_smallSupport13_28
import Theorems.hex_48.hex_14.Thm_OAI_UniversalTensorSquare_smallSupport13_29
import Theorems.hex_19.hex_4c.Thm_OAI_UniversalTensorSquare_smallSupport13_3
import Theorems.hex_cd.hex_9a.Thm_OAI_UniversalTensorSquare_smallSupport13_30
import Theorems.hex_3c.hex_ed.Thm_OAI_UniversalTensorSquare_smallSupport13_31
import Theorems.hex_d2.hex_cb.Thm_OAI_UniversalTensorSquare_smallSupport13_32
import Theorems.hex_4b.hex_10.Thm_OAI_UniversalTensorSquare_smallSupport13_33
import Theorems.hex_5b.hex_18.Thm_OAI_UniversalTensorSquare_smallSupport13_34
import Theorems.hex_d4.hex_1b.Thm_OAI_UniversalTensorSquare_smallSupport13_35
import Theorems.hex_0d.hex_8b.Thm_OAI_UniversalTensorSquare_smallSupport13_36
import Theorems.hex_e5.hex_33.Thm_OAI_UniversalTensorSquare_smallSupport13_37
import Theorems.hex_ac.hex_86.Thm_OAI_UniversalTensorSquare_smallSupport13_38
import Theorems.hex_b8.hex_9b.Thm_OAI_UniversalTensorSquare_smallSupport13_39
import Theorems.hex_31.hex_83.Thm_OAI_UniversalTensorSquare_smallSupport13_4
import Theorems.hex_3f.hex_95.Thm_OAI_UniversalTensorSquare_smallSupport13_40
import Theorems.hex_04.hex_79.Thm_OAI_UniversalTensorSquare_smallSupport13_41
import Theorems.hex_d9.hex_35.Thm_OAI_UniversalTensorSquare_smallSupport13_42
import Theorems.hex_d0.hex_50.Thm_OAI_UniversalTensorSquare_smallSupport13_43
import Theorems.hex_e4.hex_aa.Thm_OAI_UniversalTensorSquare_smallSupport13_44
import Theorems.hex_35.hex_51.Thm_OAI_UniversalTensorSquare_smallSupport13_45
import Theorems.hex_c0.hex_5f.Thm_OAI_UniversalTensorSquare_smallSupport13_46
import Theorems.hex_f7.hex_17.Thm_OAI_UniversalTensorSquare_smallSupport13_47
import Theorems.hex_75.hex_9e.Thm_OAI_UniversalTensorSquare_smallSupport13_48
import Theorems.hex_39.hex_c5.Thm_OAI_UniversalTensorSquare_smallSupport13_49
import Theorems.hex_4a.hex_2e.Thm_OAI_UniversalTensorSquare_smallSupport13_5
import Theorems.hex_bb.hex_54.Thm_OAI_UniversalTensorSquare_smallSupport13_50
import Theorems.hex_15.hex_b9.Thm_OAI_UniversalTensorSquare_smallSupport13_6
import Theorems.hex_e2.hex_09.Thm_OAI_UniversalTensorSquare_smallSupport13_7
import Theorems.hex_c9.hex_59.Thm_OAI_UniversalTensorSquare_smallSupport13_8
import Theorems.hex_9e.hex_d3.Thm_OAI_UniversalTensorSquare_smallSupport13_9

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_NumericalDegree13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Numerical Degree 13. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma smallSupports13_oai : ∀ q ∈ smallKeys13, RowSquare [4,4,3,2] q := by
  intro q hq
  simp only [smallKeys13, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowSquare_trivial _ (by decide)
  · exact smallSupport13_0
  · exact smallSupport13_1
  · exact smallSupport13_2
  · exact smallSupport13_3
  · exact smallSupport13_4
  · exact smallSupport13_5
  · exact smallSupport13_6
  · exact smallSupport13_7
  · exact smallSupport13_8
  · exact smallSupport13_9
  · exact smallSupport13_10
  · exact smallSupport13_11
  · exact smallSupport13_12
  · exact smallSupport13_13
  · exact smallSupport13_14
  · exact smallSupport13_15
  · exact smallSupport13_16
  · exact smallSupport13_17
  · exact smallSupport13_18
  · exact smallSupport13_19
  · exact smallSupport13_20
  · exact smallSupport13_21
  · exact smallSupport13_22
  · exact smallSupport13_23
  · exact smallSupport13_24
  · exact smallSupport13_25
  · exact smallSupport13_26
  · exact smallSupport13_27
  · exact smallSupport13_28
  · exact smallSupport13_29
  · exact smallSupport13_30
  · exact smallSupport13_31
  · exact smallSupport13_32
  · exact smallSupport13_33
  · exact smallSupport13_34
  · exact smallSupport13_35
  · exact smallSupport13_36
  · exact smallSupport13_37
  · exact smallSupport13_38
  · exact smallSupport13_39
  · exact smallSupport13_40
  · exact smallSupport13_41
  · exact smallSupport13_42
  · exact smallSupport13_43
  · exact smallSupport13_44
  · exact smallSupport13_45
  · exact smallSupport13_46
  · exact smallSupport13_47
  · exact smallSupport13_48
  · exact smallSupport13_49
  · exact smallSupport13_50

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.smallSupports13_oai := @OAI.UniversalTensorSquare.smallSupports13_oai
