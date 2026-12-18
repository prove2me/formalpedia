-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6954
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:51.028312+00:00
-- url     : https://prove2.me/submissions/0311877a-c488-4a71-80df-5d88107c7977

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001
import Theorems.hex_46.hex_fb.Thm_OAI_UniversalTensorSquare_sg1008

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1001 _root_.OAI.UniversalTensorSquare.sg1008

end UniversalTensorSquare
end
end OAI
