-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23397
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:35.329106+00:00
-- url     : https://prove2.me/submissions/a4b41c1a-a218-42eb-ae76-8f45c9bb5f8b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e0.hex_0b.Thm_OAI_UniversalTensorSquare_sg14308
import Theorems.hex_44.hex_e8.Thm_OAI_UniversalTensorSquare_sg1815

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14308 _root_.OAI.UniversalTensorSquare.sg1815

end UniversalTensorSquare
end
end OAI
