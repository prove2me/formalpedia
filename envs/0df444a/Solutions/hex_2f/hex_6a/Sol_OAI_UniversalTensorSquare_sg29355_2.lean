-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29355
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:26.03261+00:00
-- url     : https://prove2.me/submissions/5dd720ab-b4f5-4dae-a7a6-2edda521a112

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b0.hex_eb.Thm_OAI_UniversalTensorSquare_sg2224
import Theorems.hex_85.hex_8c.Thm_OAI_UniversalTensorSquare_sg15544

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2224 _root_.OAI.UniversalTensorSquare.sg15544

end UniversalTensorSquare
end
end OAI
