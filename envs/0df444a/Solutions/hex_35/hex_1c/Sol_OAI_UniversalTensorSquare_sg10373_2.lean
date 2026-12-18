-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10373
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:33.593507+00:00
-- url     : https://prove2.me/submissions/ddfbb6fb-dfd1-4064-8a3f-317506f1cdaa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_aa.hex_be.Thm_OAI_UniversalTensorSquare_sg6948

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6948

end UniversalTensorSquare
end
end OAI
