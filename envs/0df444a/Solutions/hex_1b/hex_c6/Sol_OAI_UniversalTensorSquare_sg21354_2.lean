-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21354
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:08.097087+00:00
-- url     : https://prove2.me/submissions/2f227a5b-51ac-4e68-98e5-a5be8ce5d0a2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_95.hex_ff.Thm_OAI_UniversalTensorSquare_sg2586
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [8,8,7,3,2,2,2,1,1,1] := by
  have h12 : RowSquare [6,4,2,1,1,1,1,1] [7,4,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg2586
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5236

end UniversalTensorSquare
end
end OAI
