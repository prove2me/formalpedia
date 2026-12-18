-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38314
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:37.815615+00:00
-- url     : https://prove2.me/submissions/2a12c500-d682-4c65-9344-abbb6ee71698

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_5d.hex_6c.Thm_OAI_UniversalTensorSquare_sg17448

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,7,5,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17448

end UniversalTensorSquare
end
end OAI
