-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42239
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:34.353067+00:00
-- url     : https://prove2.me/submissions/0d140490-e1f0-493b-a9e1-19b0a417fb55

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f2.hex_d8.Thm_OAI_UniversalTensorSquare_sg19623
import Theorems.hex_4c.hex_dc.Thm_OAI_UniversalTensorSquare_sg19128

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,11,8,6,6,5,5,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19623 _root_.OAI.UniversalTensorSquare.sg19128

end UniversalTensorSquare
end
end OAI
