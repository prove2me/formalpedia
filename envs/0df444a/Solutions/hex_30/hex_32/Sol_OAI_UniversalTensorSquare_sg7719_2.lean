-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7719
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:04.131488+00:00
-- url     : https://prove2.me/submissions/4b9b4088-78b9-452b-a107-ae590bd69993

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_90.Thm_OAI_UniversalTensorSquare_sg596
import Theorems.hex_f6.hex_61.Thm_OAI_UniversalTensorSquare_sg1349

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg596 _root_.OAI.UniversalTensorSquare.sg1349

end UniversalTensorSquare
end
end OAI
