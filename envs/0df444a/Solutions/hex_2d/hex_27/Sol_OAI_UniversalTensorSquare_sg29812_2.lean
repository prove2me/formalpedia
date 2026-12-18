-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29812
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:27.146582+00:00
-- url     : https://prove2.me/submissions/6c63f1ec-b5c0-439c-a880-85c2d4ce6113

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_b8.Thm_OAI_UniversalTensorSquare_sg8427
import Theorems.hex_b3.hex_23.Thm_OAI_UniversalTensorSquare_sg10498

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,4,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8427 _root_.OAI.UniversalTensorSquare.sg10498

end UniversalTensorSquare
end
end OAI
