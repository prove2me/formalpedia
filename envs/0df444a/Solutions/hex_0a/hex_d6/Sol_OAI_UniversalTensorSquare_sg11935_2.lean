-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11935
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:24.219893+00:00
-- url     : https://prove2.me/submissions/a01e8905-e58c-46fe-b8f7-2a92e01c462d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_5c.hex_cc.Thm_OAI_UniversalTensorSquare_sg774
import Theorems.hex_c3.hex_94.Thm_OAI_UniversalTensorSquare_sg2061

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,4,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [5,4,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg774
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2061

end UniversalTensorSquare
end
end OAI
