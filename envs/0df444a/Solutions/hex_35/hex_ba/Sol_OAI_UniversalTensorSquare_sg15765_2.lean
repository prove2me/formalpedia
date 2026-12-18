-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15765
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.070482+00:00
-- url     : https://prove2.me/submissions/59ff6a3d-56a1-4161-b0e7-60626283d9de

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_71.Thm_OAI_UniversalTensorSquare_sg4120
import Theorems.hex_87.hex_1d.Thm_OAI_UniversalTensorSquare_sg3707

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,4,3,2,1,1,1,1,1,1,1,1,1] [7,7,5,5,5,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4120 _root_.OAI.UniversalTensorSquare.sg3707

end UniversalTensorSquare
end
end OAI
