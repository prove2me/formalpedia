-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6676
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:33.210311+00:00
-- url     : https://prove2.me/submissions/4fcff982-83a9-410a-a010-045147fc0403

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_92.Thm_OAI_UniversalTensorSquare_sg67
import Theorems.hex_5a.hex_42.Thm_OAI_UniversalTensorSquare_sg3004

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [5,5,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg67 _root_.OAI.UniversalTensorSquare.sg3004

end UniversalTensorSquare
end
end OAI
