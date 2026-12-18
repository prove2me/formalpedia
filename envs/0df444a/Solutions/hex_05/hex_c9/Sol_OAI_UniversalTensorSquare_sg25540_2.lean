-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25540
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:32.329209+00:00
-- url     : https://prove2.me/submissions/0f2047f6-ac84-4e5b-809d-5f5fdb159a63

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_dd.Thm_OAI_UniversalTensorSquare_sg8425
import Theorems.hex_a8.hex_6d.Thm_OAI_UniversalTensorSquare_sg10253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,4,4,4,4,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8425 _root_.OAI.UniversalTensorSquare.sg10253

end UniversalTensorSquare
end
end OAI
