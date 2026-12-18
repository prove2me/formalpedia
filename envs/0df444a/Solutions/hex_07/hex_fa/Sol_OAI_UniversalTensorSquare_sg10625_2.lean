-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10625
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:52.586926+00:00
-- url     : https://prove2.me/submissions/3a64e9e3-b38e-41fb-8440-b0f9f641c83c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d6.hex_ba.Thm_OAI_UniversalTensorSquare_sg2260
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [5,4,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2260 _root_.OAI.UniversalTensorSquare.sg588

end UniversalTensorSquare
end
end OAI
