-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8526
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:46.58072+00:00
-- url     : https://prove2.me/submissions/649f01c8-ef98-4295-92bf-f657485550b9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [3,3,3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg999 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
