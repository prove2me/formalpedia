-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23914
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:59.896103+00:00
-- url     : https://prove2.me/submissions/8df20324-dcc8-4fa4-b283-8a6f3fa50669

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_69.hex_a6.Thm_OAI_UniversalTensorSquare_sg8721
import Theorems.hex_4a.hex_8e.Thm_OAI_UniversalTensorSquare_sg9473

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,4,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8721 _root_.OAI.UniversalTensorSquare.sg9473

end UniversalTensorSquare
end
end OAI
