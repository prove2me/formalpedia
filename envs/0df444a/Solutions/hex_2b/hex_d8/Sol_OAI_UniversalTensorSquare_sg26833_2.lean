-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26833
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:37.122489+00:00
-- url     : https://prove2.me/submissions/fa1d6b06-f04f-4159-9cc1-7025c73925d4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_5a.Thm_OAI_UniversalTensorSquare_sg8666
import Theorems.hex_b1.hex_7b.Thm_OAI_UniversalTensorSquare_sg9720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,4,3,3,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8666 _root_.OAI.UniversalTensorSquare.sg9720

end UniversalTensorSquare
end
end OAI
