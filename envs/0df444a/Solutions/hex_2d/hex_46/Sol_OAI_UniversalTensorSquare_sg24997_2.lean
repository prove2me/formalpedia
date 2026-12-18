-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24997
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:59.714008+00:00
-- url     : https://prove2.me/submissions/f9584bfc-8ff6-44cd-aa76-39048a2af87a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_8c.hex_84.Thm_OAI_UniversalTensorSquare_sg10240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,5,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10240

end UniversalTensorSquare
end
end OAI
