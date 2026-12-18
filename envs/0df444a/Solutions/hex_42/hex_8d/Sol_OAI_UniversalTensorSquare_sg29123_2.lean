-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29123
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:59.323894+00:00
-- url     : https://prove2.me/submissions/1a83d721-db89-424b-aa4b-1c9d4288617b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_13.Thm_OAI_UniversalTensorSquare_sg8500
import Theorems.hex_4e.hex_67.Thm_OAI_UniversalTensorSquare_sg10217

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,6,5,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8500 _root_.OAI.UniversalTensorSquare.sg10217

end UniversalTensorSquare
end
end OAI
