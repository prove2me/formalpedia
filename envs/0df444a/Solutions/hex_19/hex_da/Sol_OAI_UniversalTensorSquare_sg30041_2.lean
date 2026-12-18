-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30041
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:16.695585+00:00
-- url     : https://prove2.me/submissions/04a66477-d534-4788-8949-be37852cab6f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877
import Theorems.hex_d3.hex_a1.Thm_OAI_UniversalTensorSquare_sg15533

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,4,3,3,3,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [4,3,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg877
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15533

end UniversalTensorSquare
end
end OAI
