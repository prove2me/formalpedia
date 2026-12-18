-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7312
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:49.527594+00:00
-- url     : https://prove2.me/submissions/24b8f43a-79e9-4eb5-9a1d-624ee0cdf29a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_12.Thm_OAI_UniversalTensorSquare_sg890
import Theorems.hex_37.hex_18.Thm_OAI_UniversalTensorSquare_sg1033

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [4,4,4,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg890 _root_.OAI.UniversalTensorSquare.sg1033

end UniversalTensorSquare
end
end OAI
