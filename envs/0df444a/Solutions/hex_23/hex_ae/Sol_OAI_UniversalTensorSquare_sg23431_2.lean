-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23431
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:35.559712+00:00
-- url     : https://prove2.me/submissions/ea42bfb4-84d7-400b-995a-fc91d2d96d12

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e0.hex_0b.Thm_OAI_UniversalTensorSquare_sg14308
import Theorems.hex_ee.hex_bd.Thm_OAI_UniversalTensorSquare_sg1817

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14308 _root_.OAI.UniversalTensorSquare.sg1817

end UniversalTensorSquare
end
end OAI
