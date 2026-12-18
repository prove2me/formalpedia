-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38050
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:54.386632+00:00
-- url     : https://prove2.me/submissions/51a11c68-012e-415d-bb44-eeb0f69b0646

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_ee.hex_30.Thm_OAI_UniversalTensorSquare_sg5715

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,6,6,6,4,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg5715

end UniversalTensorSquare
end
end OAI
