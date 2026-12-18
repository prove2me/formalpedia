-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25870
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:11.65292+00:00
-- url     : https://prove2.me/submissions/d44e5d9f-2809-4be9-8767-e6b3bf5fd956

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_54.Thm_OAI_UniversalTensorSquare_sg8434
import Theorems.hex_f1.hex_d9.Thm_OAI_UniversalTensorSquare_sg10244

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,5,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8434 _root_.OAI.UniversalTensorSquare.sg10244

end UniversalTensorSquare
end
end OAI
