-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26328
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:48.29701+00:00
-- url     : https://prove2.me/submissions/9381ec36-37b3-493e-ad6e-ecef324eaae2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_9e.Thm_OAI_UniversalTensorSquare_sg11469
import Theorems.hex_20.hex_83.Thm_OAI_UniversalTensorSquare_sg6945

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,3,3,3,2,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11469 _root_.OAI.UniversalTensorSquare.sg6945

end UniversalTensorSquare
end
end OAI
