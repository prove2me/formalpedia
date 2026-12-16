-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1358
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:43:49.011715+00:00
-- url     : https://prove2.me/submissions/87d63389-2b6d-43a9-a6fb-cca33d53a31c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,1,1,1,1,1] [5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
