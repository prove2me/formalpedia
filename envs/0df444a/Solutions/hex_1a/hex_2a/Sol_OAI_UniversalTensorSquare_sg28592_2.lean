-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28592
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:23.67898+00:00
-- url     : https://prove2.me/submissions/49d38a0a-a0cd-4441-9051-4fdccdc4eee0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_a8.hex_2c.Thm_OAI_UniversalTensorSquare_sg10250

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,4,4,4,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10250

end UniversalTensorSquare
end
end OAI
