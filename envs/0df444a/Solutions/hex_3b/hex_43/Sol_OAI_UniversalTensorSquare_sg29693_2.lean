-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29693
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:05.250993+00:00
-- url     : https://prove2.me/submissions/3fecfc46-64a5-4ccc-8b97-f4d38f94d9b2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_e5.hex_e7.Thm_OAI_UniversalTensorSquare_sg10225

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,5,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10225

end UniversalTensorSquare
end
end OAI
