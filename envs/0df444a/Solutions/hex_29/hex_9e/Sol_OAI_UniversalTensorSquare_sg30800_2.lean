-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30800
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:28.141493+00:00
-- url     : https://prove2.me/submissions/cd89afb7-4c6a-46cb-a2ed-144e2013081f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_b5.Thm_OAI_UniversalTensorSquare_sg8423
import Theorems.hex_71.hex_5f.Thm_OAI_UniversalTensorSquare_sg10386

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,4,3,3,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8423 _root_.OAI.UniversalTensorSquare.sg10386

end UniversalTensorSquare
end
end OAI
