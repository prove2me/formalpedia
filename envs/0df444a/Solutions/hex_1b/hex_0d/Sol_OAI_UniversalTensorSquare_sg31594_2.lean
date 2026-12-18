-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31594
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:54.417046+00:00
-- url     : https://prove2.me/submissions/1481bfe1-78cc-489b-95c5-94e42530b6a4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_1a.hex_5c.Thm_OAI_UniversalTensorSquare_sg5579
import Theorems.hex_90.hex_a0.Thm_OAI_UniversalTensorSquare_sg9471

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,8,6,6,3,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,2,1,1,1,1,1,1,1] [9,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5579
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9471

end UniversalTensorSquare
end
end OAI
