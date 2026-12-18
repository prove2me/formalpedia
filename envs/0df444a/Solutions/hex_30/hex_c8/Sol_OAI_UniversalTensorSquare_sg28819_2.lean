-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28819
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:45:28.643218+00:00
-- url     : https://prove2.me/submissions/f10f5344-8579-424e-bd98-c1fbe46afde2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_41.hex_2c.Thm_OAI_UniversalTensorSquare_sg8525
import Theorems.hex_26.hex_ea.Thm_OAI_UniversalTensorSquare_sg5422

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,4,4,3,3,1,1,1] := by
  have h12 : RowSquare [7,6,2,2,1,1,1,1,1,1,1,1] [7,3,2,2,2,2,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg8525
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5422

end UniversalTensorSquare
end
end OAI
