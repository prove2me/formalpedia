-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4548
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:49.311215+00:00
-- url     : https://prove2.me/submissions/6216fa80-2b44-4205-9486-460ca1fb2376

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f5.hex_af.Thm_OAI_UniversalTensorSquare_sg7
import Theorems.hex_90.hex_2a.Thm_OAI_UniversalTensorSquare_sg2374

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,2,1,1,1] [6,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7 _root_.OAI.UniversalTensorSquare.sg2374

end UniversalTensorSquare
end
end OAI
