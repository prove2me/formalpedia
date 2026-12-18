-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8446
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:46.424753+00:00
-- url     : https://prove2.me/submissions/ff5bd6cb-6fb0-4ba2-94d9-a82622c55550

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_94.hex_1c.Thm_OAI_UniversalTensorSquare_sg1335

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,3,2,1,1,1,1,1,1] [4,3,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg1335

end UniversalTensorSquare
end
end OAI
