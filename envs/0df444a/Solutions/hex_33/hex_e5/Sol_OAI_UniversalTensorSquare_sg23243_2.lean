-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23243
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:28.710674+00:00
-- url     : https://prove2.me/submissions/0f496b71-1a15-4f04-8927-c086f946858a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_91.hex_99.Thm_OAI_UniversalTensorSquare_sg14723
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [9,8,4,3,2,2,2,2,2,1,1] [9,6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg14723
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
