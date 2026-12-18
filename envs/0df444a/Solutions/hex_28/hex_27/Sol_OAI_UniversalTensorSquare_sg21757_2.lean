-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21757
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:07.639912+00:00
-- url     : https://prove2.me/submissions/f9f7afd0-5e2c-469a-b543-43e7bc72cf8f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_8d.hex_40.Thm_OAI_UniversalTensorSquare_sg7328

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,6,5,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7328

end UniversalTensorSquare
end
end OAI
