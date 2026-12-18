-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40418
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:51.361001+00:00
-- url     : https://prove2.me/submissions/6856e031-d64f-40a1-8293-c5c92a50eefd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_13.hex_24.Thm_OAI_UniversalTensorSquare_sg17730

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,7,6,6,5,5,5,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17730

end UniversalTensorSquare
end
end OAI
