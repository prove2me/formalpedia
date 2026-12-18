-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42737
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:29.563232+00:00
-- url     : https://prove2.me/submissions/fca76fa7-1be4-4539-8369-d3a11b0e3def

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_77.hex_aa.Thm_OAI_UniversalTensorSquare_sg20536
import Theorems.hex_84.hex_3d.Thm_OAI_UniversalTensorSquare_sg17576

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,6,6,6,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20536 _root_.OAI.UniversalTensorSquare.sg17576

end UniversalTensorSquare
end
end OAI
