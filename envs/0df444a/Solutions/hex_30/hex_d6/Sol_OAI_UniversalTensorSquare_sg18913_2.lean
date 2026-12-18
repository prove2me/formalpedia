-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18913
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:06.653384+00:00
-- url     : https://prove2.me/submissions/c1fa447e-8d11-4a57-b461-978eb8ad6e00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_d7.Thm_OAI_UniversalTensorSquare_sg6470
import Theorems.hex_7a.hex_85.Thm_OAI_UniversalTensorSquare_sg1754

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,4,3,2,2,1,1,1,1,1,1,1] [3,3,3,3,3,3,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6470 _root_.OAI.UniversalTensorSquare.sg1754

end UniversalTensorSquare
end
end OAI
