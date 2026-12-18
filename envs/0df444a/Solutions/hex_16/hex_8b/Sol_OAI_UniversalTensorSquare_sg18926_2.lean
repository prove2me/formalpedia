-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18926
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:45.16561+00:00
-- url     : https://prove2.me/submissions/b0366cb6-effb-4940-b737-43297b694711

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_08.hex_68.Thm_OAI_UniversalTensorSquare_sg14134

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,7,2,2,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,6,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg14134

end UniversalTensorSquare
end
end OAI
