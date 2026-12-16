-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg475
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:41.206692+00:00
-- url     : https://prove2.me/submissions/cc866112-e654-4c37-947c-29e1973f7c27

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,2,1,1] [2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
