-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9968
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:39.675681+00:00
-- url     : https://prove2.me/submissions/e5803fc9-5a95-4f22-8788-72f839d951ab

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_45.Thm_OAI_UniversalTensorSquare_sg525
import Theorems.hex_d1.hex_3f.Thm_OAI_UniversalTensorSquare_sg2372

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,6,5,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg525 _root_.OAI.UniversalTensorSquare.sg2372

end UniversalTensorSquare
end
end OAI
