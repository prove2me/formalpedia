-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35484
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:48:49.251511+00:00
-- url     : https://prove2.me/submissions/b6526d2b-c21b-43f3-b35e-89bcee69a40e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_23.hex_43.Thm_OAI_UniversalTensorSquare_sg475
import Theorems.hex_58.hex_34.Thm_OAI_UniversalTensorSquare_sg23674
import Theorems.hex_d3.hex_78.Thm_OAI_UniversalTensorSquare_sg765

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,6,6,6,6,6,6,6,3,2,2,1] := by
  have h12 : RowSquare [12,10,5,4,3,2,2,2,2,2,2,2,2,1,1] [9,8,8,7,7,7,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg475 _root_.OAI.UniversalTensorSquare.sg23674
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg765

end UniversalTensorSquare
end
end OAI
