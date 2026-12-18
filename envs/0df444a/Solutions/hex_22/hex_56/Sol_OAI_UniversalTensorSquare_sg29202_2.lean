-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29202
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:36.396479+00:00
-- url     : https://prove2.me/submissions/62a5c865-02f0-4340-906c-4c16edf1af4e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_90.hex_25.Thm_OAI_UniversalTensorSquare_sg18244

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,4,2,1] [5,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg165 _root_.OAI.UniversalTensorSquare.sg23
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18244

end UniversalTensorSquare
end
end OAI
