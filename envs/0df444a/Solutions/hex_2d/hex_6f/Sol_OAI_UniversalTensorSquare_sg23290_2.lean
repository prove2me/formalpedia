-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23290
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:34.320745+00:00
-- url     : https://prove2.me/submissions/c3f44592-bf6d-4944-8491-28c58fd6c1c2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_29.hex_43.Thm_OAI_UniversalTensorSquare_sg6369
import Theorems.hex_f3.hex_4a.Thm_OAI_UniversalTensorSquare_sg7162

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,4,3,2,2,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6369 _root_.OAI.UniversalTensorSquare.sg7162

end UniversalTensorSquare
end
end OAI
