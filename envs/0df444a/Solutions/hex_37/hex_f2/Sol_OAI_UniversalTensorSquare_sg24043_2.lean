-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:05.907276+00:00
-- url     : https://prove2.me/submissions/e2c4e5c5-ddeb-414b-860e-0f34d95a7d27

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_d7.hex_b2.Thm_OAI_UniversalTensorSquare_sg5423
import Theorems.hex_56.hex_86.Thm_OAI_UniversalTensorSquare_sg9285

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,5,3,3,3,2,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [5,4,3,3,3,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5423
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9285

end UniversalTensorSquare
end
end OAI
