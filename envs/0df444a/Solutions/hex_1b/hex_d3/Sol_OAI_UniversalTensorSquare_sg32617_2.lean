-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32617
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:37.546123+00:00
-- url     : https://prove2.me/submissions/a8c796d0-eb07-48a5-a378-08d9e3cc280b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_18.hex_47.Thm_OAI_UniversalTensorSquare_sg20518
import Theorems.hex_fe.hex_cc.Thm_OAI_UniversalTensorSquare_sg17208

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,10,7,4,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20518 _root_.OAI.UniversalTensorSquare.sg17208

end UniversalTensorSquare
end
end OAI
