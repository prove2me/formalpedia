-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42201
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:48.5737+00:00
-- url     : https://prove2.me/submissions/d73a0976-9dc2-4f72-87c5-f6b46a8da973

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_ed.hex_70.Thm_OAI_UniversalTensorSquare_sg16440

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,7,7,7,6,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16440

end UniversalTensorSquare
end
end OAI
