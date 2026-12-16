-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1337
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:46.859957+00:00
-- url     : https://prove2.me/submissions/62bcf9c1-3bb3-42e0-b891-a2808de66253

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
