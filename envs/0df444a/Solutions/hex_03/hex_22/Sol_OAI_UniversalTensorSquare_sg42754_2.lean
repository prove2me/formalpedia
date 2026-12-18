-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42754
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:29.470638+00:00
-- url     : https://prove2.me/submissions/5ec64c87-4faf-4afd-a2b5-310ce457cce7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_cb.hex_74.Thm_OAI_UniversalTensorSquare_sg19173

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,13,7,7,5,5,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19623 _root_.OAI.UniversalTensorSquare.sg19173

end UniversalTensorSquare
end
end OAI
