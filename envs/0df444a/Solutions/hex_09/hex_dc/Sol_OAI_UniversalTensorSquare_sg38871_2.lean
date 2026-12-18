-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38871
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:00.648505+00:00
-- url     : https://prove2.me/submissions/1ea1c1cf-d2c7-490f-977c-e4fd87b76e15

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_45.hex_9f.Thm_OAI_UniversalTensorSquare_sg15773

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,7,4,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15773

end UniversalTensorSquare
end
end OAI
