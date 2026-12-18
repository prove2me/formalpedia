-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33189
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:33.016772+00:00
-- url     : https://prove2.me/submissions/2d4f5918-c38f-47d5-960d-639b0a2af061

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_4d.Thm_OAI_UniversalTensorSquare_sg20713
import Theorems.hex_c4.hex_37.Thm_OAI_UniversalTensorSquare_sg16254

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,8,8,6,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20713 _root_.OAI.UniversalTensorSquare.sg16254

end UniversalTensorSquare
end
end OAI
