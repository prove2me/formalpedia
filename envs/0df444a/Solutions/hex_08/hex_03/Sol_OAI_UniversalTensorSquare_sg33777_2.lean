-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33777
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:25.50589+00:00
-- url     : https://prove2.me/submissions/0c75aabc-ce56-41de-89b6-54777ee6073c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_a8.hex_f1.Thm_OAI_UniversalTensorSquare_sg17293

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,8,4,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17293

end UniversalTensorSquare
end
end OAI
