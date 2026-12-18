-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40600
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:33.534028+00:00
-- url     : https://prove2.me/submissions/d638f471-7fc7-4e28-9a1b-8b06675e6dbe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_89.Thm_OAI_UniversalTensorSquare_sg20515
import Theorems.hex_ff.hex_7e.Thm_OAI_UniversalTensorSquare_sg17736

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,7,6,6,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20515 _root_.OAI.UniversalTensorSquare.sg17736

end UniversalTensorSquare
end
end OAI
