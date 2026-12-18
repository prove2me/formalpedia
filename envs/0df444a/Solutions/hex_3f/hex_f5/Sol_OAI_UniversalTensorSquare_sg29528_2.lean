-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29528
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:42.95041+00:00
-- url     : https://prove2.me/submissions/cd662af4-d5f8-48f6-b3b5-40677327814a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_98.hex_68.Thm_OAI_UniversalTensorSquare_sg8441
import Theorems.hex_a4.hex_26.Thm_OAI_UniversalTensorSquare_sg10274

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,5,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8441 _root_.OAI.UniversalTensorSquare.sg10274

end UniversalTensorSquare
end
end OAI
