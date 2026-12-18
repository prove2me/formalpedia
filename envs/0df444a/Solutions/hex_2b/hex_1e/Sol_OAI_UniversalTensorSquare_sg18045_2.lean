-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg18045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:05.020096+00:00
-- url     : https://prove2.me/submissions/943c183a-c3d8-400a-a5d5-e2a27647a15a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55
import Theorems.hex_9a.hex_23.Thm_OAI_UniversalTensorSquare_sg12509

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,4,3,2,1,1,1,1,1,1,1,1,1,1] [7,7,7,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg55 _root_.OAI.UniversalTensorSquare.sg12509

end UniversalTensorSquare
end
end OAI
