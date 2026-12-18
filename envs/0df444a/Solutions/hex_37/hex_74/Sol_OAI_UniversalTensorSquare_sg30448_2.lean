-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30448
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:03:28.140929+00:00
-- url     : https://prove2.me/submissions/844cefd6-031c-4c73-a7c3-7fc79d55b7f4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_c9.Thm_OAI_UniversalTensorSquare_sg8438
import Theorems.hex_08.hex_69.Thm_OAI_UniversalTensorSquare_sg10306

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,6,6,4,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8438 _root_.OAI.UniversalTensorSquare.sg10306

end UniversalTensorSquare
end
end OAI
