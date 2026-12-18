-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21790
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:08.731924+00:00
-- url     : https://prove2.me/submissions/2ce828da-f245-4615-80f5-5f157e8d676b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_4a.hex_00.Thm_OAI_UniversalTensorSquare_sg7307

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,5,5,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7307

end UniversalTensorSquare
end
end OAI
