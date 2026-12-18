-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31964
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:08.746382+00:00
-- url     : https://prove2.me/submissions/e369db66-a764-40eb-92a8-0d1dead0660b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_54.hex_83.Thm_OAI_UniversalTensorSquare_sg14981
import Theorems.hex_08.hex_81.Thm_OAI_UniversalTensorSquare_sg15272

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [14,12,6,5,4,3,2,2,2,2,2,2,1,1] [10,9,9,9,9,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14981 _root_.OAI.UniversalTensorSquare.sg15272

end UniversalTensorSquare
end
end OAI
