-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30529
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:41.400583+00:00
-- url     : https://prove2.me/submissions/9d9e219d-841c-4bec-bf91-451c83bb7582

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_cb.hex_18.Thm_OAI_UniversalTensorSquare_sg10394

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,4,4,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10394

end UniversalTensorSquare
end
end OAI
