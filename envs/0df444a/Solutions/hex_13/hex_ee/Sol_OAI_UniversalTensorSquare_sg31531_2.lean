-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31531
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:57.579248+00:00
-- url     : https://prove2.me/submissions/effef6cb-3c79-40c9-a85f-81c10173133b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_12.hex_e7.Thm_OAI_UniversalTensorSquare_sg6915
import Theorems.hex_1d.hex_4e.Thm_OAI_UniversalTensorSquare_sg8494

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,7,6,6,4,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,4,3,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6915
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8494

end UniversalTensorSquare
end
end OAI
