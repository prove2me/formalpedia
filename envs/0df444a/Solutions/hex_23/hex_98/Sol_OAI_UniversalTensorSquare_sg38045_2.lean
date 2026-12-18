-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:22.13789+00:00
-- url     : https://prove2.me/submissions/578b934c-4a61-4f2f-a1aa-24f3d82cd627

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_2e.hex_c7.Thm_OAI_UniversalTensorSquare_sg241
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,6,4,2,2,2,2,2] := by
  have h12 : RowSquare [11,10,5,4,3,3,2,2,2,2,2,2,2,1,1] [10,10,6,6,5,5,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg241
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg838

end UniversalTensorSquare
end
end OAI
