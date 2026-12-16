-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6788
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:55.137526+00:00
-- url     : https://prove2.me/submissions/9d8948a4-67de-4490-9a91-1cf66a5ee2dd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,4,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
