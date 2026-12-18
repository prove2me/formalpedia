-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21716
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:49.990493+00:00
-- url     : https://prove2.me/submissions/16fa5af9-83c8-4f74-9552-84fa0576d5e2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_01.hex_0c.Thm_OAI_UniversalTensorSquare_sg7350

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,5,5,5,5,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7350

end UniversalTensorSquare
end
end OAI
