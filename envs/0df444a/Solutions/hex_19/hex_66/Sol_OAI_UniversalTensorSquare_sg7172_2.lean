-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7172
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:28.500133+00:00
-- url     : https://prove2.me/submissions/d978671a-57d8-4959-94a3-c1418b16cd45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_b3.Thm_OAI_UniversalTensorSquare_sg1378
import Theorems.hex_75.hex_90.Thm_OAI_UniversalTensorSquare_sg596

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [6,6,5,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1378 _root_.OAI.UniversalTensorSquare.sg596

end UniversalTensorSquare
end
end OAI
