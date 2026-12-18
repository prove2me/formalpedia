-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26638
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:03.397083+00:00
-- url     : https://prove2.me/submissions/8a14ed44-b4d7-4da5-971e-76c4f5e5581b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_88.hex_ae.Thm_OAI_UniversalTensorSquare_sg10214

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,4,4,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10214

end UniversalTensorSquare
end
end OAI
