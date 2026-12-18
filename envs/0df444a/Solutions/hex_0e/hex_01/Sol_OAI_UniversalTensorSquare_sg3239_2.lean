-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3239
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:30.512815+00:00
-- url     : https://prove2.me/submissions/742bd432-5e49-4906-8985-1cdefa4d39a7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,2,1,1,1,1,1] [15] :=
  (rowSquare_trivial [4,4,2,1,1,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
