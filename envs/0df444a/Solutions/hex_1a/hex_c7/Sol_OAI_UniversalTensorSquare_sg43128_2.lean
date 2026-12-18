-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:11.640844+00:00
-- url     : https://prove2.me/submissions/88fa4232-4c46-495b-b295-ad9eb9ce0565

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_5c.hex_cc.Thm_OAI_UniversalTensorSquare_sg774
import Theorems.hex_de.hex_8d.Thm_OAI_UniversalTensorSquare_sg12567

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,9,8,8,5,4,3,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [7,7,4,4,3,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg774
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12567

end UniversalTensorSquare
end
end OAI
