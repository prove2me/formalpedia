-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31920
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:17.178217+00:00
-- url     : https://prove2.me/submissions/e346ae1a-2b76-4159-adda-1009e7743afe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_33.hex_03.Thm_OAI_UniversalTensorSquare_sg61
import Theorems.hex_d3.hex_a1.Thm_OAI_UniversalTensorSquare_sg15533
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [17,6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,4,1,1] [10] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg61
  have h34 : RowSquare [8,6,3,2,2,2,2,2,2,2,1,1] [8,6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15533 _root_.OAI.UniversalTensorSquare.sg5
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI
