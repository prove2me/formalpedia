-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9837
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:36.763628+00:00
-- url     : https://prove2.me/submissions/59f0a191-2e68-4bf5-9058-69c93022e787

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_b3.Thm_OAI_UniversalTensorSquare_sg1378
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,5,5,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1378 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
