-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23927
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:17.536006+00:00
-- url     : https://prove2.me/submissions/e96fb42c-133c-4f95-baa8-6db7ade2dcc4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_d6.hex_76.Thm_OAI_UniversalTensorSquare_sg11251
import Theorems.hex_26.hex_ea.Thm_OAI_UniversalTensorSquare_sg5422

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,4,4,4,3,1,1] := by
  have h12 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1] [7,5,5,4,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg11251
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5422

end UniversalTensorSquare
end
end OAI
