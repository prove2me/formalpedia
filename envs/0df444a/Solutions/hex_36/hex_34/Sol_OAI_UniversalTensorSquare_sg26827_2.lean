-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26827
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:28.384968+00:00
-- url     : https://prove2.me/submissions/6642e642-54a7-43fe-9212-4f13460a6d5d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_15.Thm_OAI_UniversalTensorSquare_sg8457
import Theorems.hex_da.hex_a2.Thm_OAI_UniversalTensorSquare_sg10391

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,4,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8457 _root_.OAI.UniversalTensorSquare.sg10391

end UniversalTensorSquare
end
end OAI
