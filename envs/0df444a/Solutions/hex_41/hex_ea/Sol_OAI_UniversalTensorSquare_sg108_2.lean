-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg108
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:17.913854+00:00
-- url     : https://prove2.me/submissions/8994e114-8157-4bbc-b173-f0d756f702cd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6] [6] :=
  (rowSquare_trivial [6] (by decide))

end UniversalTensorSquare
end
end OAI
