-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8780
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:03.713827+00:00
-- url     : https://prove2.me/submissions/fc3751e9-f6ce-464e-822a-38da72d28a98

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_05.hex_13.Thm_OAI_UniversalTensorSquare_sg789

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,2,2,2] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [3,3,2,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg789

end UniversalTensorSquare
end
end OAI
