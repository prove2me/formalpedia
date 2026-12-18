-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32406
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:36.242223+00:00
-- url     : https://prove2.me/submissions/f92f10ab-d4a8-46c3-8f8c-ef6f0139d97f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_57.Thm_OAI_UniversalTensorSquare_sg20509
import Theorems.hex_65.hex_b8.Thm_OAI_UniversalTensorSquare_sg17213

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,8,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20509 _root_.OAI.UniversalTensorSquare.sg17213

end UniversalTensorSquare
end
end OAI
