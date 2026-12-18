-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24623
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:45.314742+00:00
-- url     : https://prove2.me/submissions/8d9e5c18-7938-44b1-beb3-00275996666d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_ed.Thm_OAI_UniversalTensorSquare_sg8400
import Theorems.hex_33.hex_5e.Thm_OAI_UniversalTensorSquare_sg10624

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,5,5,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8400 _root_.OAI.UniversalTensorSquare.sg10624

end UniversalTensorSquare
end
end OAI
