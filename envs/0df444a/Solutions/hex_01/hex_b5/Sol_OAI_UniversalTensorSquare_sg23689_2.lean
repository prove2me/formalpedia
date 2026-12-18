-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23689
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:01.40539+00:00
-- url     : https://prove2.me/submissions/98a66559-bfa1-4d40-b2f8-4e0bd4d8afe2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_a3.Thm_OAI_UniversalTensorSquare_sg11736
import Theorems.hex_af.hex_a5.Thm_OAI_UniversalTensorSquare_sg6398

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [7,7,7,7,7,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11736 _root_.OAI.UniversalTensorSquare.sg6398

end UniversalTensorSquare
end
end OAI
