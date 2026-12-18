-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10105
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.08896+00:00
-- url     : https://prove2.me/submissions/b4049822-f7cb-4514-bca4-574e61e2cc0a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_66.hex_18.Thm_OAI_UniversalTensorSquare_sg2626
import Theorems.hex_52.hex_1e.Thm_OAI_UniversalTensorSquare_sg324

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,1,1,1,1,1,1] [5,5,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2626 _root_.OAI.UniversalTensorSquare.sg324

end UniversalTensorSquare
end
end OAI
