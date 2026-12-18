-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32427
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:19.247522+00:00
-- url     : https://prove2.me/submissions/398e72d3-4289-4692-94e7-b0c79e1a2dd8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_9a.Thm_OAI_UniversalTensorSquare_sg14034
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_7b.hex_a0.Thm_OAI_UniversalTensorSquare_sg20423

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,8,5,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1] [6,6,6,6,5,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14034 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20423

end UniversalTensorSquare
end
end OAI
