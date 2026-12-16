-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3269
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:57.344698+00:00
-- url     : https://prove2.me/submissions/bfcbc9e7-967e-475d-8d62-b7b2717c2490

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_68.hex_45.Thm_OAI_UniversalTensorSquare_sg2752

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,2,1,1,1,1,1] [5,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg2752

end UniversalTensorSquare
end
end OAI
