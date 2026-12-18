-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11280
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:43.179821+00:00
-- url     : https://prove2.me/submissions/e4d95449-e834-460c-9c7b-d426588f630a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_1b.Thm_OAI_UniversalTensorSquare_sg1756
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,2,1,1,1,1,1,1,1,1,1] [4,4,4,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1756 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
