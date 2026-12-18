-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13074
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:05.543512+00:00
-- url     : https://prove2.me/submissions/aec5daac-0af7-4546-8d7c-2ddd8fd28599

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_5e.hex_b1.Thm_OAI_UniversalTensorSquare_sg749
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [7,5,3,2,2,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1,1] [8,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg749
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
