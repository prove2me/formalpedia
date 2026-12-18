-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:00.897573+00:00
-- url     : https://prove2.me/submissions/bbd5b244-2bd4-4540-976d-204bd64e8133

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_58.hex_53.Thm_OAI_UniversalTensorSquare_sg9256

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,4,4,4,2,2,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [5,5,3,3,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg4747
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9256

end UniversalTensorSquare
end
end OAI
