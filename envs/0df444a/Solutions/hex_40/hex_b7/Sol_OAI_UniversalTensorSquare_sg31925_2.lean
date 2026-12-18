-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31925
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:15.459706+00:00
-- url     : https://prove2.me/submissions/d0a09b6a-c574-41eb-834c-7e02e9c9c8b8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_02.hex_e4.Thm_OAI_UniversalTensorSquare_sg17146
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_fc.hex_da.Thm_OAI_UniversalTensorSquare_sg151

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [18,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,8,3,2,2,2,2,2,2,2,1,1] [14,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17146 _root_.OAI.UniversalTensorSquare.sg42
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg151

end UniversalTensorSquare
end
end OAI
