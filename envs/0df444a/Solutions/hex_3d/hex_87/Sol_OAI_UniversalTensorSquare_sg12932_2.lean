-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12932
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.695088+00:00
-- url     : https://prove2.me/submissions/56fcd710-ceeb-4430-b2d9-3be3bbcb3652

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ab.hex_69.Thm_OAI_UniversalTensorSquare_sg4167
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,3,2,1,1,1,1,1,1,1,1] [4,4,4,4,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4167 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
