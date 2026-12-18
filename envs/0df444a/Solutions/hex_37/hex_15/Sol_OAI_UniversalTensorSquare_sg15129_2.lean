-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15129
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:38.244732+00:00
-- url     : https://prove2.me/submissions/0365499a-7686-49e2-b094-5ecbe9792bbb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_0b.Thm_OAI_UniversalTensorSquare_sg2274
import Theorems.hex_9d.hex_8c.Thm_OAI_UniversalTensorSquare_sg4379

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,2,2,1,1,1,1,1,1,1,1,1,1] [6,6,5,4,4,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2274 _root_.OAI.UniversalTensorSquare.sg4379

end UniversalTensorSquare
end
end OAI
