-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34770
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:46.117378+00:00
-- url     : https://prove2.me/submissions/590b6c4d-683d-4b96-8338-bb834f6cbe6d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0e.hex_c6.Thm_OAI_UniversalTensorSquare_sg20512
import Theorems.hex_77.hex_3b.Thm_OAI_UniversalTensorSquare_sg17327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,6,6,6,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20512 _root_.OAI.UniversalTensorSquare.sg17327

end UniversalTensorSquare
end
end OAI
