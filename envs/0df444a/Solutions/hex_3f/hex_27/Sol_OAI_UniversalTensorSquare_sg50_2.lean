-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg50
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.126626+00:00
-- url     : https://prove2.me/submissions/ec9a005d-c7a8-436e-9f79-35a7783f25b9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [1,1,1,1,1,1] [6] :=
  (rowSquare_trivial [1,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
