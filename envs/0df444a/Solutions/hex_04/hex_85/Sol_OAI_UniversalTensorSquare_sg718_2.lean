-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg718
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:29.644347+00:00
-- url     : https://prove2.me/submissions/3e77a504-d77e-484a-b3aa-152112862644

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [1,1,1,1,1,1,1,1,1,1] [10] :=
  (rowSquare_trivial [1,1,1,1,1,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
