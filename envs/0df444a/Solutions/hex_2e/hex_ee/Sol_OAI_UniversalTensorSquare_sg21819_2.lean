-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21819
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:55.081938+00:00
-- url     : https://prove2.me/submissions/43dd3055-8262-429c-9086-50d4a596d914

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_06.hex_31.Thm_OAI_UniversalTensorSquare_sg7312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,5,5,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7312

end UniversalTensorSquare
end
end OAI
