-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26179
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:20.905621+00:00
-- url     : https://prove2.me/submissions/36e8933a-a5c0-4dea-8947-221a0d85b6a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_72.hex_f7.Thm_OAI_UniversalTensorSquare_sg5533
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_c2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8995

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,7,3,3,3,2,1,1] := by
  have h12 : RowSquare [7,6,1,1,1,1,1,1,1,1] [6,4,3,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5533 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8995

end UniversalTensorSquare
end
end OAI
