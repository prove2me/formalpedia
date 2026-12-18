-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29956
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:28.658293+00:00
-- url     : https://prove2.me/submissions/8bb203a5-c501-4d1d-9534-d4ff42a6e183

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_f2.hex_9d.Thm_OAI_UniversalTensorSquare_sg8532
import Theorems.hex_be.hex_88.Thm_OAI_UniversalTensorSquare_sg5504

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1] [8,3,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8532
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5504

end UniversalTensorSquare
end
end OAI
