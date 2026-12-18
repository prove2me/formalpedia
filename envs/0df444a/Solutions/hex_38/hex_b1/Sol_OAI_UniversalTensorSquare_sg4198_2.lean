-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4198
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:47.202093+00:00
-- url     : https://prove2.me/submissions/eea3970e-582d-45f9-95bf-dff1d39678b1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_f3.Thm_OAI_UniversalTensorSquare_rowSquare_even
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3,1,1,1] [4,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_even [2,2,2] [2,2,2] 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro r hr; fin_cases hr <;> decide)) _root_.OAI.UniversalTensorSquare.sg891

end UniversalTensorSquare
end
end OAI
