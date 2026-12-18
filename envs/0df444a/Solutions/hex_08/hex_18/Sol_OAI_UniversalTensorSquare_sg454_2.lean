-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg454
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:27.948752+00:00
-- url     : https://prove2.me/submissions/d4059a12-a22c-4b25-9b43-a0424fb09ae6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1,1,1,1,1] [9] :=
  (rowSquare_trivial [3,1,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
