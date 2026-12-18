-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36611
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:20.803739+00:00
-- url     : https://prove2.me/submissions/9a488647-1e8d-4f97-8cbf-15007db1ec6f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_55.hex_bd.Thm_OAI_UniversalTensorSquare_sg17218

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,7,7,7,7,4,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17218

end UniversalTensorSquare
end
end OAI
