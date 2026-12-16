-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1499
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:33.236255+00:00
-- url     : https://prove2.me/submissions/de437ae4-a700-451e-9b6d-6cf2382b567a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,1,1,1,1] [3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
