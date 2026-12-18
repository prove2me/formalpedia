-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24585
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:40:19.948651+00:00
-- url     : https://prove2.me/submissions/9d367f8b-570d-425d-a492-3a42b9eb7a52

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_2d.hex_dc.Thm_OAI_UniversalTensorSquare_sg7250
import Theorems.hex_82.hex_d9.Thm_OAI_UniversalTensorSquare_sg9755

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,4,4,3,3,2,2,2,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg7250
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9755

end UniversalTensorSquare
end
end OAI
