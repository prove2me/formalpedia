-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21525
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:48.790252+00:00
-- url     : https://prove2.me/submissions/913733f9-fc42-4dea-9557-6608607741d5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e4.hex_0e.Thm_OAI_UniversalTensorSquare_sg2550
import Theorems.hex_1d.hex_4e.Thm_OAI_UniversalTensorSquare_sg8494

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [10,4,4,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2550 _root_.OAI.UniversalTensorSquare.sg8494

end UniversalTensorSquare
end
end OAI
