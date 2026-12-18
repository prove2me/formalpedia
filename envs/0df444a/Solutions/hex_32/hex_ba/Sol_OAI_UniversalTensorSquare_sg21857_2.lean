-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21857
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:46.311762+00:00
-- url     : https://prove2.me/submissions/17667d3b-e40a-4539-b3bd-eb304c5d3662

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_18.hex_d9.Thm_OAI_UniversalTensorSquare_sg3913
import Theorems.hex_10.hex_a1.Thm_OAI_UniversalTensorSquare_sg6780

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,5,3,3,3,2,1] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,4,3,2,2,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg3913
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6780

end UniversalTensorSquare
end
end OAI
