-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36321
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:47.826853+00:00
-- url     : https://prove2.me/submissions/2bbe885b-fa02-42b7-9e5c-3ed9e62eb53d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_8c.hex_22.Thm_OAI_UniversalTensorSquare_sg17373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,8,5,5,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17373

end UniversalTensorSquare
end
end OAI
