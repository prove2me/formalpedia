-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg460
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:32:41.140013+00:00
-- url     : https://prove2.me/submissions/c25d435a-80bd-4e9e-88ea-00cdc116006c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,2,1,1,1,1] [4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg74

end UniversalTensorSquare
end
end OAI
