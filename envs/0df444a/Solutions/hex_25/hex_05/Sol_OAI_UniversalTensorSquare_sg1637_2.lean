-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1637
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:38.004251+00:00
-- url     : https://prove2.me/submissions/03bccf57-83d6-44d5-85af-027673289b28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_a4.hex_b2.Thm_OAI_UniversalTensorSquare_sg940

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1] [4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg940

end UniversalTensorSquare
end
end OAI
