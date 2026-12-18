-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30042
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:38:58.47427+00:00
-- url     : https://prove2.me/submissions/0e353b50-e630-4202-a4b9-a06708b2ee22

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_8c.hex_dd.Thm_OAI_UniversalTensorSquare_sg9909

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,4,3,3,3,2,2,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [9,4,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6 _root_.OAI.UniversalTensorSquare.sg5275
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9909

end UniversalTensorSquare
end
end OAI
