-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23485
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:10.33077+00:00
-- url     : https://prove2.me/submissions/2f833520-f7f2-42f7-ba82-6db4a49b10c4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_65.hex_0c.Thm_OAI_UniversalTensorSquare_sg6021
import Theorems.hex_7a.hex_19.Thm_OAI_UniversalTensorSquare_sg3914

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,4,4,3,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,2,2,1,1,1,1,1,1,1] [8,4,3,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg6021
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg3914

end UniversalTensorSquare
end
end OAI
