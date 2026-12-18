-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30910
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:35.982621+00:00
-- url     : https://prove2.me/submissions/0be74095-a0f7-43b4-af20-f83d639dceb3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_02.hex_4f.Thm_OAI_UniversalTensorSquare_sg10311

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,5,4,3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10311

end UniversalTensorSquare
end
end OAI
