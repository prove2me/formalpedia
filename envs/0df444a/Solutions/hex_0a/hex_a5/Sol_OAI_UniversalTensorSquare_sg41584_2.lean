-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41584
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:36.124789+00:00
-- url     : https://prove2.me/submissions/dfc87ec1-01ec-4b76-b443-b9b824954a53

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_e1.Thm_OAI_UniversalTensorSquare_sg20766
import Theorems.hex_06.hex_62.Thm_OAI_UniversalTensorSquare_sg16321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,7,7,5,5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20766 _root_.OAI.UniversalTensorSquare.sg16321

end UniversalTensorSquare
end
end OAI
