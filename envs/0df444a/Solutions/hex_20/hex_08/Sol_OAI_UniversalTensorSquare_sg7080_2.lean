-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7080
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:07.533469+00:00
-- url     : https://prove2.me/submissions/0db0f3c2-1618-46e9-8b10-c944b9e47280

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_da.Thm_OAI_UniversalTensorSquare_sg1388
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [5,5,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1388 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
