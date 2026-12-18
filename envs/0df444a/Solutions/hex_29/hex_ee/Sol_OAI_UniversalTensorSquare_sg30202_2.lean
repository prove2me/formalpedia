-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30202
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:17.914069+00:00
-- url     : https://prove2.me/submissions/f6c6ea78-b4c1-4c10-9d35-f39f8d0ee839

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_a8.hex_0f.Thm_OAI_UniversalTensorSquare_sg879
import Theorems.hex_ab.hex_e0.Thm_OAI_UniversalTensorSquare_sg15535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,5,4,4,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [4,3,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg879
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15535

end UniversalTensorSquare
end
end OAI
