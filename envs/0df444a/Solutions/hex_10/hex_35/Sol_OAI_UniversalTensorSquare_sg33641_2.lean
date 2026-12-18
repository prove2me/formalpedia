-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33641
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:58.138758+00:00
-- url     : https://prove2.me/submissions/1a7722cd-3be7-49d8-a425-3460a4db6f88

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_a8.hex_f1.Thm_OAI_UniversalTensorSquare_sg17293

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,8,8,8,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17293

end UniversalTensorSquare
end
end OAI
