-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1176
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:56.296147+00:00
-- url     : https://prove2.me/submissions/e6289a1a-8995-4a37-9a7c-ef4712a0e67f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e8.hex_a2.Thm_OAI_UniversalTensorSquare_rowSquare_short
import Theorems.hex_cd.hex_f8.Thm_OAI_UniversalTensorSquare_sg226

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1,1] [10,1] :=
  rowSquare_join (by unfold RowJoin; decide) (@rowSquare_short [2,1,1] [3,1] 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) _root_.OAI.UniversalTensorSquare.sg226

end UniversalTensorSquare
end
end OAI
