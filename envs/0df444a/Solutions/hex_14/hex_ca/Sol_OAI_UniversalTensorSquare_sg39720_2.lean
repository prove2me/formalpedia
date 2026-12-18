-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39720
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:46.450834+00:00
-- url     : https://prove2.me/submissions/056ce226-61c8-4f5f-b79f-a8fa80d5bd49

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_2e.hex_f0.Thm_OAI_UniversalTensorSquare_sg17542

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,7,3,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17542

end UniversalTensorSquare
end
end OAI
