-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30277
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:17.701483+00:00
-- url     : https://prove2.me/submissions/eb98d034-09d8-473e-948c-3b1d6c18e758

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_1b.hex_8a.Thm_OAI_UniversalTensorSquare_sg10364

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,5,4,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10364

end UniversalTensorSquare
end
end OAI
