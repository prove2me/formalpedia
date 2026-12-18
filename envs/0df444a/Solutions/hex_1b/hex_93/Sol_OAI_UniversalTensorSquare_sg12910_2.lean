-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12910
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:17.726038+00:00
-- url     : https://prove2.me/submissions/e23c2a79-5c81-4e96-b069-58d28d953e72

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_d0.hex_db.Thm_OAI_UniversalTensorSquare_sg3998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,2,2,2,2,2,1,1] [7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [6,4] [6,4] 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg3998

end UniversalTensorSquare
end
end OAI
