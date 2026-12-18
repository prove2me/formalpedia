-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23636
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:01.03194+00:00
-- url     : https://prove2.me/submissions/6541f0c3-bfdb-48b5-80f8-e72523b12c00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9d.hex_90.Thm_OAI_UniversalTensorSquare_sg6900
import Theorems.hex_47.hex_ba.Thm_OAI_UniversalTensorSquare_sg8708

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,4,4,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6900 _root_.OAI.UniversalTensorSquare.sg8708

end UniversalTensorSquare
end
end OAI
