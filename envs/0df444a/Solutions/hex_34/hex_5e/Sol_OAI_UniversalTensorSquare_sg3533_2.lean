-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3533
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:58.904834+00:00
-- url     : https://prove2.me/submissions/e71b1fc9-810f-4c1e-b58f-fbf2ad230c8a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_fd.hex_7e.Thm_OAI_UniversalTensorSquare_sg2707

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1,1] [3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg2707

end UniversalTensorSquare
end
end OAI
