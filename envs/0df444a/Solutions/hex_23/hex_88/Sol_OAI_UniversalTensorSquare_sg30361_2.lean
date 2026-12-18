-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30361
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:40.742161+00:00
-- url     : https://prove2.me/submissions/bb9ab8e8-9e5b-48df-8f8f-a46e782a250b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_7b.hex_a1.Thm_OAI_UniversalTensorSquare_sg8538
import Theorems.hex_6b.hex_4a.Thm_OAI_UniversalTensorSquare_sg5488

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,4,4,2,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1] [8,3,3,3,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8538
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5488

end UniversalTensorSquare
end
end OAI
