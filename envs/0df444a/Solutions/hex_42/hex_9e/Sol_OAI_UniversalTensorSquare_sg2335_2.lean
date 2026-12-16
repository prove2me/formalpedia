-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2335
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:05:06.78877+00:00
-- url     : https://prove2.me/submissions/13f1f638-e3ac-4ef9-989f-ee1a7503bd2b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_78.Thm_OAI_UniversalTensorSquare_sg20
import Theorems.hex_ac.hex_05.Thm_OAI_UniversalTensorSquare_sg516

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,3] [5,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20 _root_.OAI.UniversalTensorSquare.sg516

end UniversalTensorSquare
end
end OAI
