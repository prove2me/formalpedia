-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2100
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:12.576289+00:00
-- url     : https://prove2.me/submissions/ca1cfd2d-32cf-4f22-b3ae-ad3452fa755f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_76.hex_0a.Thm_OAI_UniversalTensorSquare_sg109

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,1,1,1,1,1] [9,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [3,3] [2,2,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg109

end UniversalTensorSquare
end
end OAI
