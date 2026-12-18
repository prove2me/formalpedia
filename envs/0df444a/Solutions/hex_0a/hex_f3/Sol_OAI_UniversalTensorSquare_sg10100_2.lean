-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.050248+00:00
-- url     : https://prove2.me/submissions/e20f5781-ec69-4170-9b74-c66f4b857b76

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_20.Thm_OAI_UniversalTensorSquare_sg2636
import Theorems.hex_a0.hex_c6.Thm_OAI_UniversalTensorSquare_sg312

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,2,1,1,1,1,1,1] [5,3,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2636 _root_.OAI.UniversalTensorSquare.sg312

end UniversalTensorSquare
end
end OAI
