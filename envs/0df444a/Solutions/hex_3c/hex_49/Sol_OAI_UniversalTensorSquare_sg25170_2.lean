-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25170
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:40.374855+00:00
-- url     : https://prove2.me/submissions/22a21808-4ad0-4ea8-8765-71dffc85791c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_7c.hex_1d.Thm_OAI_UniversalTensorSquare_sg9673

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,4,4,4,4,2,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [4,4,4,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9673

end UniversalTensorSquare
end
end OAI
