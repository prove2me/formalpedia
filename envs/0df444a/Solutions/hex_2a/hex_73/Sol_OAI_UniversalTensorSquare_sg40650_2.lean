-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40650
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:37.118516+00:00
-- url     : https://prove2.me/submissions/c61073fc-9dd0-4be6-bc72-4511ce607c02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_2d.hex_c7.Thm_OAI_UniversalTensorSquare_sg17688

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,7,7,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17688

end UniversalTensorSquare
end
end OAI
