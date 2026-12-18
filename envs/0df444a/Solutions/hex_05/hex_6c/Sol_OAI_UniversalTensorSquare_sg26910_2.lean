-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26910
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:58:41.411439+00:00
-- url     : https://prove2.me/submissions/4a9918e9-42d3-4c48-b9b7-acf87038925c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_ce.hex_b6.Thm_OAI_UniversalTensorSquare_sg10327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,8,6,3,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10327

end UniversalTensorSquare
end
end OAI
