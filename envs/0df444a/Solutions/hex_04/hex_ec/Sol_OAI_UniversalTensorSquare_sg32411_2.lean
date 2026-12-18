-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32411
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:36.30819+00:00
-- url     : https://prove2.me/submissions/4a2f0cd0-2e81-4f6b-9dca-703aa4f1ff73

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_75.hex_2d.Thm_OAI_UniversalTensorSquare_sg17197

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,8,3,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17197

end UniversalTensorSquare
end
end OAI
