-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12153
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:34.587538+00:00
-- url     : https://prove2.me/submissions/0f3012c4-5019-4a85-b470-1ec600b87e54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459
import Theorems.hex_7c.hex_94.Thm_OAI_UniversalTensorSquare_sg2547

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,5,2,2,2,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [4,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg459
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2547

end UniversalTensorSquare
end
end OAI
