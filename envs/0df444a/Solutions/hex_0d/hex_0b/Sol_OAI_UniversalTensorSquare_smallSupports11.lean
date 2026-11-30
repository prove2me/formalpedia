-- Prove2me | solution 1 for OAI.UniversalTensorSquare.smallSupports11
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T00:28:48.66823+00:00
-- url     : https://prove2.me/submissions/c1b74023-c8e6-4266-a59c-3eeb2be6166b

import Mathlib
import Definitions.hex_7d.hex_31.Def_OAIQ259US004
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_9e.hex_9b.Thm_OAI_UniversalTensorSquare_smallSupport11_0
import Theorems.hex_55.hex_cd.Thm_OAI_UniversalTensorSquare_smallSupport11_1
import Theorems.hex_96.hex_c4.Thm_OAI_UniversalTensorSquare_smallSupport11_10
import Theorems.hex_50.hex_ce.Thm_OAI_UniversalTensorSquare_smallSupport11_11
import Theorems.hex_78.hex_72.Thm_OAI_UniversalTensorSquare_smallSupport11_12
import Theorems.hex_62.hex_eb.Thm_OAI_UniversalTensorSquare_smallSupport11_13
import Theorems.hex_23.hex_7f.Thm_OAI_UniversalTensorSquare_smallSupport11_14
import Theorems.hex_a8.hex_db.Thm_OAI_UniversalTensorSquare_smallSupport11_15
import Theorems.hex_9f.hex_55.Thm_OAI_UniversalTensorSquare_smallSupport11_16
import Theorems.hex_1a.hex_35.Thm_OAI_UniversalTensorSquare_smallSupport11_17
import Theorems.hex_04.hex_01.Thm_OAI_UniversalTensorSquare_smallSupport11_18
import Theorems.hex_27.hex_3e.Thm_OAI_UniversalTensorSquare_smallSupport11_19
import Theorems.hex_ec.hex_f5.Thm_OAI_UniversalTensorSquare_smallSupport11_2
import Theorems.hex_ef.hex_e2.Thm_OAI_UniversalTensorSquare_smallSupport11_20
import Theorems.hex_12.hex_ca.Thm_OAI_UniversalTensorSquare_smallSupport11_21
import Theorems.hex_20.hex_c7.Thm_OAI_UniversalTensorSquare_smallSupport11_22
import Theorems.hex_c8.hex_44.Thm_OAI_UniversalTensorSquare_smallSupport11_23
import Theorems.hex_2d.hex_8d.Thm_OAI_UniversalTensorSquare_smallSupport11_24
import Theorems.hex_ae.hex_d5.Thm_OAI_UniversalTensorSquare_smallSupport11_25
import Theorems.hex_1e.hex_df.Thm_OAI_UniversalTensorSquare_smallSupport11_26
import Theorems.hex_59.hex_52.Thm_OAI_UniversalTensorSquare_smallSupport11_27
import Theorems.hex_1a.hex_04.Thm_OAI_UniversalTensorSquare_smallSupport11_3
import Theorems.hex_87.hex_a5.Thm_OAI_UniversalTensorSquare_smallSupport11_4
import Theorems.hex_17.hex_46.Thm_OAI_UniversalTensorSquare_smallSupport11_5
import Theorems.hex_dd.hex_47.Thm_OAI_UniversalTensorSquare_smallSupport11_6
import Theorems.hex_5f.hex_aa.Thm_OAI_UniversalTensorSquare_smallSupport11_7
import Theorems.hex_46.hex_b0.Thm_OAI_UniversalTensorSquare_smallSupport11_8
import Theorems.hex_7a.hex_03.Thm_OAI_UniversalTensorSquare_smallSupport11_9

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_NumericalDegree11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Numerical Degree 11. -/

section

noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

lemma smallSupports11_oai : ∀ q ∈ smallKeys11, RowSquare [4,3,3,1] q := by
  intro q hq
  simp only [smallKeys11, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowSquare_trivial _ (by decide)
  · exact smallSupport11_0
  · exact smallSupport11_1
  · exact smallSupport11_2
  · exact smallSupport11_3
  · exact smallSupport11_4
  · exact smallSupport11_5
  · exact smallSupport11_6
  · exact smallSupport11_7
  · exact smallSupport11_8
  · exact smallSupport11_9
  · exact smallSupport11_10
  · exact smallSupport11_11
  · exact smallSupport11_12
  · exact smallSupport11_13
  · exact smallSupport11_14
  · exact smallSupport11_15
  · exact smallSupport11_16
  · exact smallSupport11_17
  · exact smallSupport11_18
  · exact smallSupport11_19
  · exact smallSupport11_20
  · exact smallSupport11_21
  · exact smallSupport11_22
  · exact smallSupport11_23
  · exact smallSupport11_24
  · exact smallSupport11_25
  · exact smallSupport11_26
  · exact smallSupport11_27

end UniversalTensorSquare
end
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.smallSupports11_oai := @OAI.UniversalTensorSquare.smallSupports11_oai
