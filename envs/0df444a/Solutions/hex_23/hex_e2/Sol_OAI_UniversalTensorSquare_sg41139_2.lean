-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41139
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:48.558121+00:00
-- url     : https://prove2.me/submissions/0e5fd4ff-a188-447f-b22d-06625961b615

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_24.hex_4c.Thm_OAI_UniversalTensorSquare_sg14624
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,8,8,7,3,3,3,3,2,1,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [9,6,6,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg14624
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20633

end UniversalTensorSquare
end
end OAI
