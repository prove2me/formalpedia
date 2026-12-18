-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7213
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:15.270329+00:00
-- url     : https://prove2.me/submissions/a8e683f4-9114-46c0-8c85-1a05ce59ee4c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_24.hex_15.Thm_OAI_UniversalTensorSquare_sg1382
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [7,5,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1382 _root_.OAI.UniversalTensorSquare.sg595

end UniversalTensorSquare
end
end OAI
