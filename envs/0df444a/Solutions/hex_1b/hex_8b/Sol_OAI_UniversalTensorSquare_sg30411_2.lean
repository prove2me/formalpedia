-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30411
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:27.568494+00:00
-- url     : https://prove2.me/submissions/fa5c0ab8-3c4b-4f40-9a6f-219fee6acf33

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a3.hex_03.Thm_OAI_UniversalTensorSquare_sg8660
import Theorems.hex_f9.hex_1c.Thm_OAI_UniversalTensorSquare_sg9794

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,5,4,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8660 _root_.OAI.UniversalTensorSquare.sg9794

end UniversalTensorSquare
end
end OAI
