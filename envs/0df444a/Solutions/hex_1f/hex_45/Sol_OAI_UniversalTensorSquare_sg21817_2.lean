-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21817
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:55.143568+00:00
-- url     : https://prove2.me/submissions/c3c43325-4c7d-4c12-9089-66202c9392a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_e1.hex_4c.Thm_OAI_UniversalTensorSquare_sg7346

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,6,5,5,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7346

end UniversalTensorSquare
end
end OAI
