-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9987
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:40.239465+00:00
-- url     : https://prove2.me/submissions/14322a54-d69b-495d-a228-e30a4b47d1fb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_b3.Thm_OAI_UniversalTensorSquare_sg1378
import Theorems.hex_50.hex_3b.Thm_OAI_UniversalTensorSquare_sg1348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,7,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1378 _root_.OAI.UniversalTensorSquare.sg1348

end UniversalTensorSquare
end
end OAI
