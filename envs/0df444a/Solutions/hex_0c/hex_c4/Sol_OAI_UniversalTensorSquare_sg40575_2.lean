-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40575
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:14.86949+00:00
-- url     : https://prove2.me/submissions/f2cd1b13-1e3d-4b1b-a73f-4b63e9954672

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_72.hex_6d.Thm_OAI_UniversalTensorSquare_sg17601

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,5,5,5,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17601

end UniversalTensorSquare
end
end OAI
