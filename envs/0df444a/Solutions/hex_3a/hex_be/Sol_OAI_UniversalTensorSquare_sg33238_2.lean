-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33238
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:35.252618+00:00
-- url     : https://prove2.me/submissions/0f4c5726-e408-40e9-8750-aee238112c3f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_30.hex_d6.Thm_OAI_UniversalTensorSquare_sg18913
import Theorems.hex_38.hex_ea.Thm_OAI_UniversalTensorSquare_sg19725

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,5,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18913 _root_.OAI.UniversalTensorSquare.sg19725

end UniversalTensorSquare
end
end OAI
