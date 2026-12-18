-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.137507+00:00
-- url     : https://prove2.me/submissions/d1a15d5a-4fb3-4fdb-95ab-a64e68d707c5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,1,1] [6] :=
  (rowSquare_trivial [2,2,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
