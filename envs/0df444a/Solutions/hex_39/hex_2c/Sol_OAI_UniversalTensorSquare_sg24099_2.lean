-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24099
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:44.923817+00:00
-- url     : https://prove2.me/submissions/a92d4bf1-b9c2-474a-900a-33385d7df3bb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_4e.hex_67.Thm_OAI_UniversalTensorSquare_sg10217

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,5,4,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10217

end UniversalTensorSquare
end
end OAI
