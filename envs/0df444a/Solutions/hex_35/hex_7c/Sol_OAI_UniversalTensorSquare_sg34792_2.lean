-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34792
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:01.370255+00:00
-- url     : https://prove2.me/submissions/bf47aa14-b790-4cd4-be86-6ad5fdaf63b5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_19.Thm_OAI_UniversalTensorSquare_sg839
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_75.hex_86.Thm_OAI_UniversalTensorSquare_sg8037

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,7,4,4,4,2,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,4,3,2,1,1,1,1,1,1,1,1,1,1] [5,5,5,4,4,4,4,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg839 _root_.OAI.UniversalTensorSquare.sg20316
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8037

end UniversalTensorSquare
end
end OAI
