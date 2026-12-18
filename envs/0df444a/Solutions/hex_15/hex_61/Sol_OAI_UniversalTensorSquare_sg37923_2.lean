-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37923
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:35.891384+00:00
-- url     : https://prove2.me/submissions/7b08fb43-e742-47d6-9327-a5bd35987d9f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_63.hex_e5.Thm_OAI_UniversalTensorSquare_sg20535
import Theorems.hex_d3.hex_21.Thm_OAI_UniversalTensorSquare_sg17429

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,7,7,5,3,3,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20535 _root_.OAI.UniversalTensorSquare.sg17429

end UniversalTensorSquare
end
end OAI
