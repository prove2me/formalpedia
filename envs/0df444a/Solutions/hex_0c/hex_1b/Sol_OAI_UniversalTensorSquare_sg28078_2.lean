-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28078
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:42.167847+00:00
-- url     : https://prove2.me/submissions/fd9ea928-0835-44bd-ba1f-ba43188e3860

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_23.hex_63.Thm_OAI_UniversalTensorSquare_sg20981
import Theorems.hex_a8.hex_0f.Thm_OAI_UniversalTensorSquare_sg879

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,5,4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [8,6,3,2,2,2,2,2,2,2,1,1] [8,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg20981
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg879

end UniversalTensorSquare
end
end OAI
