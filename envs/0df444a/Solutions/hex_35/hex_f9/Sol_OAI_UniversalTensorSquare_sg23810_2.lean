-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23810
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:57.002641+00:00
-- url     : https://prove2.me/submissions/c93ae48e-e856-4323-87ce-02a3e19c7db0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_49.hex_88.Thm_OAI_UniversalTensorSquare_sg8350
import Theorems.hex_f2.hex_9d.Thm_OAI_UniversalTensorSquare_sg8532

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,4,4,4,4,2,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [4,3,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg8350
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8532

end UniversalTensorSquare
end
end OAI
