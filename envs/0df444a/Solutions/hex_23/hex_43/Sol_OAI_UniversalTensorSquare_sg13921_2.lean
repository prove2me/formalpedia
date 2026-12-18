-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13921
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:55.968417+00:00
-- url     : https://prove2.me/submissions/a8fc5dd0-6253-4b48-8a68-5475adedcaa6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_ad.Thm_OAI_UniversalTensorSquare_sg2314
import Theorems.hex_92.hex_da.Thm_OAI_UniversalTensorSquare_sg3031

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,4,4,4,4,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2314 _root_.OAI.UniversalTensorSquare.sg3031

end UniversalTensorSquare
end
end OAI
