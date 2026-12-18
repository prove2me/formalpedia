-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.51196+00:00
-- url     : https://prove2.me/submissions/650a9749-c86d-4b8e-825e-40f52993a287

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_0b.Thm_OAI_UniversalTensorSquare_sg2274
import Theorems.hex_85.hex_b2.Thm_OAI_UniversalTensorSquare_sg4377

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,2,2,1,1,1,1,1,1,1,1,1,1] [6,6,5,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2274 _root_.OAI.UniversalTensorSquare.sg4377

end UniversalTensorSquare
end
end OAI
