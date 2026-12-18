-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6922
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:31.05349+00:00
-- url     : https://prove2.me/submissions/5d38e665-63e8-4162-9b8c-6177dc9bccfd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg998 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
