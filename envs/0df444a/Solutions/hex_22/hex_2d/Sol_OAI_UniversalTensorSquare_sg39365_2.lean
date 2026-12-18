-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39365
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:01.928945+00:00
-- url     : https://prove2.me/submissions/268479ba-4601-46af-92a7-e3ab92aacec7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_f0.hex_8e.Thm_OAI_UniversalTensorSquare_sg17714

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,7,7,5,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17714

end UniversalTensorSquare
end
end OAI
