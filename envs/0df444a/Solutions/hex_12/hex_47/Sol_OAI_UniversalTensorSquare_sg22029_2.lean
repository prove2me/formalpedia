-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22029
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:09.463575+00:00
-- url     : https://prove2.me/submissions/edcc14f5-2701-4b5a-9103-886aba2f2747

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_ec.hex_fb.Thm_OAI_UniversalTensorSquare_sg4846
import Theorems.hex_2a.hex_58.Thm_OAI_UniversalTensorSquare_sg6631

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,7,6,5,2,1,1,1] := by
  have h12 : RowSquare [7,5,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg4846
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6631

end UniversalTensorSquare
end
end OAI
