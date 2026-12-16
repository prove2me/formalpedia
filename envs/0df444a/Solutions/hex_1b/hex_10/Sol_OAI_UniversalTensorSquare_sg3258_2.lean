-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3258
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:57.302606+00:00
-- url     : https://prove2.me/submissions/60b3ad01-5fd2-4159-8cac-549e94249e08

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_0d.hex_80.Thm_OAI_UniversalTensorSquare_sg1001

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,3,1,1,1,1,1,1,1] [3,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg1001

end UniversalTensorSquare
end
end OAI
