-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24639
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:45.919331+00:00
-- url     : https://prove2.me/submissions/be6005a1-af77-499a-82c2-f1c0d9be0f28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_08.hex_99.Thm_OAI_UniversalTensorSquare_sg9892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,5,5,5,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9892

end UniversalTensorSquare
end
end OAI
