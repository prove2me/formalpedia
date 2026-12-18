-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42768
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:29.941831+00:00
-- url     : https://prove2.me/submissions/450e447d-9c4f-443c-a860-f10e3787b1ea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_94.hex_87.Thm_OAI_UniversalTensorSquare_sg17844

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,7,6,6,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17844

end UniversalTensorSquare
end
end OAI
