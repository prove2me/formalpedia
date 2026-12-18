-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7931
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:39.049843+00:00
-- url     : https://prove2.me/submissions/831fb1bb-c212-4512-951b-8bb9d66c7df4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_14.hex_07.Thm_OAI_UniversalTensorSquare_sg1188
import Theorems.hex_d6.hex_5a.Thm_OAI_UniversalTensorSquare_sg496

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,2,2,2,1,1] [6,6,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1188 _root_.OAI.UniversalTensorSquare.sg496

end UniversalTensorSquare
end
end OAI
