-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26800
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:27.846201+00:00
-- url     : https://prove2.me/submissions/6ee03498-b7c2-46f6-8cd1-369ce5e9567a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_8a.hex_63.Thm_OAI_UniversalTensorSquare_sg10475

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,3,3,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10475

end UniversalTensorSquare
end
end OAI
