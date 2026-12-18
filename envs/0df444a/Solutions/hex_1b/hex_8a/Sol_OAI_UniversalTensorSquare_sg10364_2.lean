-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10364
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:21.265635+00:00
-- url     : https://prove2.me/submissions/154c1bc4-6998-40ee-85b9-81e0ab0c4cae

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_de.hex_6c.Thm_OAI_UniversalTensorSquare_sg6943

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6943

end UniversalTensorSquare
end
end OAI
