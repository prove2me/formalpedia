-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9906
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:30.373654+00:00
-- url     : https://prove2.me/submissions/d072f92c-bf64-460d-9e42-94922ddc2052

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_da.hex_25.Thm_OAI_UniversalTensorSquare_sg1391
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [7,4,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1391 _root_.OAI.UniversalTensorSquare.sg1331

end UniversalTensorSquare
end
end OAI
