-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22076
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:09.184617+00:00
-- url     : https://prove2.me/submissions/70092129-2037-49da-bb30-a721138675cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_ec.hex_fb.Thm_OAI_UniversalTensorSquare_sg4846
import Theorems.hex_c5.hex_8d.Thm_OAI_UniversalTensorSquare_sg6645

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,7,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg4846
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6645

end UniversalTensorSquare
end
end OAI
