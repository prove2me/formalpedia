-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35905
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:39.938734+00:00
-- url     : https://prove2.me/submissions/124ebade-3715-40ab-a576-2a736bcd50d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_27.hex_cb.Thm_OAI_UniversalTensorSquare_sg20531
import Theorems.hex_41.hex_fd.Thm_OAI_UniversalTensorSquare_sg17554

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,6,5,5,4,4,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20531 _root_.OAI.UniversalTensorSquare.sg17554

end UniversalTensorSquare
end
end OAI
