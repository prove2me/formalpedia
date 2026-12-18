-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7056
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:07.581486+00:00
-- url     : https://prove2.me/submissions/44cfbf9e-bc4f-42a3-98fb-ef7ebb802cde

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [5,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg915 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
