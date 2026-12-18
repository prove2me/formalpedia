-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:38.080179+00:00
-- url     : https://prove2.me/submissions/53f7d1b9-8ef2-45be-98a4-c7437dab4905

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_0d.hex_83.Thm_OAI_UniversalTensorSquare_sg9838

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,4,4,4,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9838

end UniversalTensorSquare
end
end OAI
