-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7718
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:03.900889+00:00
-- url     : https://prove2.me/submissions/60ab78ef-9cb9-4f1b-be0b-92674cfc1fc8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_c4.Thm_OAI_UniversalTensorSquare_sg903
import Theorems.hex_48.hex_0c.Thm_OAI_UniversalTensorSquare_sg1007

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg903 _root_.OAI.UniversalTensorSquare.sg1007

end UniversalTensorSquare
end
end OAI
