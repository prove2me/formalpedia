-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:56.221891+00:00
-- url     : https://prove2.me/submissions/925110e1-c4bc-4a92-9ae4-00dbaa493c57

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1] [4] :=
  (rowSquare_trivial [3,1] (by decide))

end UniversalTensorSquare
end
end OAI
