-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34227
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:59.007605+00:00
-- url     : https://prove2.me/submissions/34bc35b0-7fa2-46ba-8649-174fb459e310

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_59.hex_99.Thm_OAI_UniversalTensorSquare_sg17300

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,7,5,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17300

end UniversalTensorSquare
end
end OAI
