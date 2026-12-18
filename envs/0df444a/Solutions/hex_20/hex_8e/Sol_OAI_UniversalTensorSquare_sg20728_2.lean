-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20728
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:39.030881+00:00
-- url     : https://prove2.me/submissions/38a86ed8-95cf-44f0-8d01-2b164b6ea7e0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,8,3,2,1,1,1,1,1,1,1,1,1] [5,5,3,3,3,2,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2] [2,2] 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg14467

end UniversalTensorSquare
end
end OAI
