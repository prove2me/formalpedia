-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31469
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:19.846169+00:00
-- url     : https://prove2.me/submissions/b7766c0d-0d1c-4638-b0ce-7007768955d1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_cc.hex_d4.Thm_OAI_UniversalTensorSquare_sg10351

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,6,6,6,5,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10351

end UniversalTensorSquare
end
end OAI
