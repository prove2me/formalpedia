-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23854
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:58.334878+00:00
-- url     : https://prove2.me/submissions/d6dd77a9-a3c3-4401-8a26-081a26c19e1a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415
import Theorems.hex_7b.hex_fd.Thm_OAI_UniversalTensorSquare_sg10276

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,4,4,4,4,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8415 _root_.OAI.UniversalTensorSquare.sg10276

end UniversalTensorSquare
end
end OAI
