-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32735
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:53.755747+00:00
-- url     : https://prove2.me/submissions/5bcc3d73-fa4a-4024-8553-f70897c93a33

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_18.Thm_OAI_UniversalTensorSquare_sg20525
import Theorems.hex_8c.hex_c6.Thm_OAI_UniversalTensorSquare_sg17231

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,9,9,8,8,7,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20525 _root_.OAI.UniversalTensorSquare.sg17231

end UniversalTensorSquare
end
end OAI
