-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35959
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:44.946872+00:00
-- url     : https://prove2.me/submissions/dc7c9936-8e78-4b07-9d6c-a0d0a8b3cc17

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_59.hex_90.Thm_OAI_UniversalTensorSquare_sg17224

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,6,6,6,6,5,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17224

end UniversalTensorSquare
end
end OAI
