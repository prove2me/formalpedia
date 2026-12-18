-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24370
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:45.482899+00:00
-- url     : https://prove2.me/submissions/4704d80c-6104-4bff-93f8-6c2a811759bb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_0a.hex_f3.Thm_OAI_UniversalTensorSquare_sg10100
import Theorems.hex_55.hex_b6.Thm_OAI_UniversalTensorSquare_sg6927

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,6,5,5,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,3,3,3,3,3,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg10100
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6927

end UniversalTensorSquare
end
end OAI
