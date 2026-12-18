-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23634
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:01.022656+00:00
-- url     : https://prove2.me/submissions/faaa5790-153b-4d33-b86a-0fab981163a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105
import Theorems.hex_a4.hex_52.Thm_OAI_UniversalTensorSquare_sg6230

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,4,4,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10105 _root_.OAI.UniversalTensorSquare.sg6230

end UniversalTensorSquare
end
end OAI
