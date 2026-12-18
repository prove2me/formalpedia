-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:23.787503+00:00
-- url     : https://prove2.me/submissions/e7d174af-024b-4106-a8c9-53322e4728c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9f.hex_60.Thm_OAI_UniversalTensorSquare_sg166
import Theorems.hex_07.hex_99.Thm_OAI_UniversalTensorSquare_sg15611
import Theorems.hex_a5.hex_b6.Thm_OAI_UniversalTensorSquare_sg12571

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,8,5,2,2,2,2,2,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [6,6,4,4,4,3,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg166 _root_.OAI.UniversalTensorSquare.sg15611
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12571

end UniversalTensorSquare
end
end OAI
