-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36372
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:06.072544+00:00
-- url     : https://prove2.me/submissions/cb0ee2cc-4770-448d-8c51-5e0ef2f70647

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e3.hex_c2.Thm_OAI_UniversalTensorSquare_sg1682
import Theorems.hex_20.hex_e9.Thm_OAI_UniversalTensorSquare_sg14310
import Theorems.hex_ab.hex_73.Thm_OAI_UniversalTensorSquare_sg11234

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,6,6,6,5,5,4,4,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [5,5,5,5,5,5,2,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1682 _root_.OAI.UniversalTensorSquare.sg14310
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11234

end UniversalTensorSquare
end
end OAI
