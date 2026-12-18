-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23405
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:11.531032+00:00
-- url     : https://prove2.me/submissions/8a5b632d-76d1-4ff1-a695-651f80dd1813

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_37.Thm_OAI_UniversalTensorSquare_sg427
import Theorems.hex_f3.hex_9a.Thm_OAI_UniversalTensorSquare_sg548
import Theorems.hex_ce.hex_ca.Thm_OAI_UniversalTensorSquare_sg8715

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,3,2,1,1,1,1,1] [11,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg427 _root_.OAI.UniversalTensorSquare.sg548
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8715

end UniversalTensorSquare
end
end OAI
