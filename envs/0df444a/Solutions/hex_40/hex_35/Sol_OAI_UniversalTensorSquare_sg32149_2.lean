-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:15.010059+00:00
-- url     : https://prove2.me/submissions/6907e5de-f240-4415-8db4-404cca9e592d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_20.hex_e9.Thm_OAI_UniversalTensorSquare_sg14310
import Theorems.hex_c2.hex_da.Thm_OAI_UniversalTensorSquare_sg21348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,9,8,8,8,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14310 _root_.OAI.UniversalTensorSquare.sg21348

end UniversalTensorSquare
end
end OAI
