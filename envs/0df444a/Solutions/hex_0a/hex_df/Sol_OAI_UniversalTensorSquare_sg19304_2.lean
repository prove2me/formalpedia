-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19304
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.896251+00:00
-- url     : https://prove2.me/submissions/e32c194d-ee98-49fe-a8d6-d55c60fd4146

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_10.hex_81.Thm_OAI_UniversalTensorSquare_sg15128

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,3,2,2,1,1,1,1,1,1,1,1,1,1] [8,6,5,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg15128

end UniversalTensorSquare
end
end OAI
