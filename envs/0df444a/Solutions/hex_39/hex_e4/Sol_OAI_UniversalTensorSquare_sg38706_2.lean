-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38706
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:53.868951+00:00
-- url     : https://prove2.me/submissions/072e9f45-f68b-4a2b-b2a4-5f602f542fd4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_a2.Thm_OAI_UniversalTensorSquare_sg280
import Theorems.hex_22.hex_f2.Thm_OAI_UniversalTensorSquare_sg18914
import Theorems.hex_8f.hex_58.Thm_OAI_UniversalTensorSquare_sg11208

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,7,3,3,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [7,6,4,3,3,3,3,3,3,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg280 _root_.OAI.UniversalTensorSquare.sg18914
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11208

end UniversalTensorSquare
end
end OAI
