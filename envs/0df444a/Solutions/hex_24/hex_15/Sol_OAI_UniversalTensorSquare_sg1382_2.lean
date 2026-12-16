-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1382
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:50.794596+00:00
-- url     : https://prove2.me/submissions/c903eddc-53aa-4e71-8a74-23ef41dbd2f6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_31.hex_b0.Thm_OAI_UniversalTensorSquare_sg589

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1] [4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg589

end UniversalTensorSquare
end
end OAI
