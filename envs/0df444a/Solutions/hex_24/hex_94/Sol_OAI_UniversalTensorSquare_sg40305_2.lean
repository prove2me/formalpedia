-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40305
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:44.473483+00:00
-- url     : https://prove2.me/submissions/75ab94b1-eba6-40c5-a66d-f02a0508859d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_c7.Thm_OAI_UniversalTensorSquare_sg20716
import Theorems.hex_c0.hex_0c.Thm_OAI_UniversalTensorSquare_sg16445

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,7,7,7,6,5,5,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20716 _root_.OAI.UniversalTensorSquare.sg16445

end UniversalTensorSquare
end
end OAI
