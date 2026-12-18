-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10375
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:33.661375+00:00
-- url     : https://prove2.me/submissions/7b0a60c7-d9d8-4687-be74-d0845f9362fd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_67.hex_9b.Thm_OAI_UniversalTensorSquare_sg6949

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,5,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6949

end UniversalTensorSquare
end
end OAI
