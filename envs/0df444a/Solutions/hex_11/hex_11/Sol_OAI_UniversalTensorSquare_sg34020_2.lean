-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34020
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:24.639682+00:00
-- url     : https://prove2.me/submissions/43edf24d-c8ea-40ff-8b28-fd378087d62b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dc.Thm_OAI_UniversalTensorSquare_sg20742
import Theorems.hex_ea.hex_a9.Thm_OAI_UniversalTensorSquare_sg16237

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,9,7,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20742 _root_.OAI.UniversalTensorSquare.sg16237

end UniversalTensorSquare
end
end OAI
