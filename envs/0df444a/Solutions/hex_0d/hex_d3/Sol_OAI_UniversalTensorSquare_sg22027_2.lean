-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22027
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:16.443303+00:00
-- url     : https://prove2.me/submissions/b7b880ef-d478-490a-ad4e-9dca6637b383

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_f5.hex_a4.Thm_OAI_UniversalTensorSquare_sg7317

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,7,6,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7317

end UniversalTensorSquare
end
end OAI
