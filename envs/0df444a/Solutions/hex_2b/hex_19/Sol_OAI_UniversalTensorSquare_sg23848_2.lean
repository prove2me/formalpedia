-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23848
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:58.201461+00:00
-- url     : https://prove2.me/submissions/cb59bb11-b0e1-4ff9-9f62-1ceb5774390a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_08.Thm_OAI_UniversalTensorSquare_sg8489
import Theorems.hex_f4.hex_28.Thm_OAI_UniversalTensorSquare_sg10301

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,4,4,3,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8489 _root_.OAI.UniversalTensorSquare.sg10301

end UniversalTensorSquare
end
end OAI
