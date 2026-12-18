-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10396
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:34.954684+00:00
-- url     : https://prove2.me/submissions/11c38784-4811-4344-9729-391321e91928

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337
import Theorems.hex_50.hex_3b.Thm_OAI_UniversalTensorSquare_sg1348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,6,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1337 _root_.OAI.UniversalTensorSquare.sg1348

end UniversalTensorSquare
end
end OAI
