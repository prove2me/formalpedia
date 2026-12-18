-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12082
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:17.211206+00:00
-- url     : https://prove2.me/submissions/7dbdcd9f-2ad9-4466-90fb-bbd13e0408f0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg2555

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,3,3,3,3,2,2,1] := by
  have h12 : RowSquare [4,2,1,1,1,1] [4,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg459
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2555

end UniversalTensorSquare
end
end OAI
