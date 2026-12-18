-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26570
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:18.549395+00:00
-- url     : https://prove2.me/submissions/f86b0945-3fc6-4d8b-aea8-38cf6b42acb8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_67.hex_9b.Thm_OAI_UniversalTensorSquare_sg6949

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,3,3,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg6949

end UniversalTensorSquare
end
end OAI
