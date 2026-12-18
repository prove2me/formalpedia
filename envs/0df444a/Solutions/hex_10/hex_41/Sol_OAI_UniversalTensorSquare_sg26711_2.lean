-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26711
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:16.780735+00:00
-- url     : https://prove2.me/submissions/dc17ccd2-a9b8-4d0f-b777-c8cff5b557b7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_8a.hex_63.Thm_OAI_UniversalTensorSquare_sg10369

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,6,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10369

end UniversalTensorSquare
end
end OAI
