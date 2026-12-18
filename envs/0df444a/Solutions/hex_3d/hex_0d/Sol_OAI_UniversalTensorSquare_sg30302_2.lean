-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30302
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:35.870989+00:00
-- url     : https://prove2.me/submissions/6308661f-3ccf-454a-bcca-39cc72a90478

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_6d.hex_d3.Thm_OAI_UniversalTensorSquare_sg339
import Theorems.hex_f4.hex_4c.Thm_OAI_UniversalTensorSquare_sg21119

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,2,2,2,2,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [5,3,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg339
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21119

end UniversalTensorSquare
end
end OAI
