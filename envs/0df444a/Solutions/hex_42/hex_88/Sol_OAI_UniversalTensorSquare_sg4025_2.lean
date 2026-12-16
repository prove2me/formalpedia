-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4025
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:38.374944+00:00
-- url     : https://prove2.me/submissions/b8a17aaa-0941-4448-b167-67a5fbabf547

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,1,1,1,1,1] [3,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg890

end UniversalTensorSquare
end
end OAI
