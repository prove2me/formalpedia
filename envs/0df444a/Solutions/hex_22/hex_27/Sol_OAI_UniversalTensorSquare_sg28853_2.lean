-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28853
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:37.452662+00:00
-- url     : https://prove2.me/submissions/fa1e6bae-6fc2-4ed2-bace-3649e7c31477

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_cf.hex_e8.Thm_OAI_UniversalTensorSquare_sg10381

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,5,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10381

end UniversalTensorSquare
end
end OAI
