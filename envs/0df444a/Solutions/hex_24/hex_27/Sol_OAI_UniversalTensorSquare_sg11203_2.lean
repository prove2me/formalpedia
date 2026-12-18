-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11203
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:01.111722+00:00
-- url     : https://prove2.me/submissions/9623b85a-2a6f-4f6e-acb5-9fd490c1d976

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_65.Thm_OAI_UniversalTensorSquare_sg1945
import Theorems.hex_96.hex_fc.Thm_OAI_UniversalTensorSquare_sg1498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1,1,1,1] [7,3,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1945 _root_.OAI.UniversalTensorSquare.sg1498

end UniversalTensorSquare
end
end OAI
