-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9140
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.042737+00:00
-- url     : https://prove2.me/submissions/8dfcdec4-115a-4eb4-85f5-dc41b18efc83

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_2c.hex_97.Thm_OAI_UniversalTensorSquare_sg8167

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [6,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg8167

end UniversalTensorSquare
end
end OAI
