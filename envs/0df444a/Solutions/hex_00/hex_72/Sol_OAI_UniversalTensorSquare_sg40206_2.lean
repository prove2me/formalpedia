-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40206
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:41.43664+00:00
-- url     : https://prove2.me/submissions/ac1ca777-5542-444e-abbb-4f6fcbce1c60

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_1c.hex_51.Thm_OAI_UniversalTensorSquare_sg20053

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,4,4,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18911 _root_.OAI.UniversalTensorSquare.sg20053

end UniversalTensorSquare
end
end OAI
