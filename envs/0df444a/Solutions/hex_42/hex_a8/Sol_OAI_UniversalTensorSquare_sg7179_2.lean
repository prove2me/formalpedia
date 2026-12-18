-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7179
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:14.541896+00:00
-- url     : https://prove2.me/submissions/6355013e-b2c7-4cf0-994c-04c111fe955a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_25.Thm_OAI_UniversalTensorSquare_sg1391
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [7,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1391 _root_.OAI.UniversalTensorSquare.sg587

end UniversalTensorSquare
end
end OAI
