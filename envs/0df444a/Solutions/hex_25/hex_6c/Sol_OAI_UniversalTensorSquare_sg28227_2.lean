-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28227
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:09.763498+00:00
-- url     : https://prove2.me/submissions/c4a6b1cd-af9e-4761-b52a-4236f8ac8e02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_21.hex_1a.Thm_OAI_UniversalTensorSquare_sg6004
import Theorems.hex_93.hex_5d.Thm_OAI_UniversalTensorSquare_sg10290

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,5,4,3,3,3,3,2,2,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1,1] [7,5,5,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg6004
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg10290

end UniversalTensorSquare
end
end OAI
