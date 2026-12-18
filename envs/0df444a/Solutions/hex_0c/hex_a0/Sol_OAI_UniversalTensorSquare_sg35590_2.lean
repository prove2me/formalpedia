-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35590
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:30.675156+00:00
-- url     : https://prove2.me/submissions/cbc6b070-04f2-45e4-a7de-a490efdc6a65

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_10.Thm_OAI_UniversalTensorSquare_sg20529
import Theorems.hex_bb.hex_b1.Thm_OAI_UniversalTensorSquare_sg17215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,7,7,6,6,6,6,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20529 _root_.OAI.UniversalTensorSquare.sg17215

end UniversalTensorSquare
end
end OAI
