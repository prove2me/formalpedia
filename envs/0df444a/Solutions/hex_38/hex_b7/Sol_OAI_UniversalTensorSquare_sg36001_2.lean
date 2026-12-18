-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:54.166724+00:00
-- url     : https://prove2.me/submissions/5990fbe0-608c-4c37-8274-e852e17402fd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_9e.hex_59.Thm_OAI_UniversalTensorSquare_sg17456

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,6,6,3,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17456

end UniversalTensorSquare
end
end OAI
