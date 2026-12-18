-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29016
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:44.965365+00:00
-- url     : https://prove2.me/submissions/a2570f95-71cf-4b6f-aaef-33caebbc44cc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_6b.hex_e1.Thm_OAI_UniversalTensorSquare_sg10260

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,5,4,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10260

end UniversalTensorSquare
end
end OAI
