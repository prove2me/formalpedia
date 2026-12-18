-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11427
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:43.156707+00:00
-- url     : https://prove2.me/submissions/b6d74e53-9d72-48c3-b591-959f86bff483

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_35.hex_48.Thm_OAI_UniversalTensorSquare_sg2251
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1,1] [3,3,3,2,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2251 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
