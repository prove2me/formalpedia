-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26494
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:12.795+00:00
-- url     : https://prove2.me/submissions/11c0e0fa-bd16-42eb-ba7c-df2c9834b1d8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_f3.Thm_OAI_UniversalTensorSquare_sg8479
import Theorems.hex_0a.hex_97.Thm_OAI_UniversalTensorSquare_sg10393

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8479 _root_.OAI.UniversalTensorSquare.sg10393

end UniversalTensorSquare
end
end OAI
