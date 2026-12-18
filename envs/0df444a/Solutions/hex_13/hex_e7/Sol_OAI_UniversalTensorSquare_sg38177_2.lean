-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38177
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:05.461639+00:00
-- url     : https://prove2.me/submissions/8b5d8db2-ecb7-4c8b-b97b-a00a050b6d85

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d9.hex_22.Thm_OAI_UniversalTensorSquare_sg20521
import Theorems.hex_5f.hex_cd.Thm_OAI_UniversalTensorSquare_sg17413

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,7,5,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20521 _root_.OAI.UniversalTensorSquare.sg17413

end UniversalTensorSquare
end
end OAI
