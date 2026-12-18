-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:05.953563+00:00
-- url     : https://prove2.me/submissions/472a9953-c6a1-4728-88c3-2226665dddd5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_e2.Thm_OAI_UniversalTensorSquare_sg20651
import Theorems.hex_0e.hex_c5.Thm_OAI_UniversalTensorSquare_sg16674

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,9,7,4,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20651 _root_.OAI.UniversalTensorSquare.sg16674

end UniversalTensorSquare
end
end OAI
