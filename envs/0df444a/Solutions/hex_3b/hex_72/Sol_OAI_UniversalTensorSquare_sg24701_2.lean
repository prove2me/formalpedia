-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24701
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:20.133747+00:00
-- url     : https://prove2.me/submissions/437d0043-3149-47aa-8ed5-d887509cbdc5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_01.hex_36.Thm_OAI_UniversalTensorSquare_sg9085

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,5,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [9,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5579 _root_.OAI.UniversalTensorSquare.sg6
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9085

end UniversalTensorSquare
end
end OAI
