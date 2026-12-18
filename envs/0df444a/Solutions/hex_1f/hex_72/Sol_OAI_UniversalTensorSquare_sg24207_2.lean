-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24207
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:45.577538+00:00
-- url     : https://prove2.me/submissions/c8b69cc5-9693-42ac-87a1-b03283c0eb71

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_2d.hex_22.Thm_OAI_UniversalTensorSquare_sg10099
import Theorems.hex_12.hex_e7.Thm_OAI_UniversalTensorSquare_sg6915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,6,6,4,3,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,3,3,3,3,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg10099
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6915

end UniversalTensorSquare
end
end OAI
