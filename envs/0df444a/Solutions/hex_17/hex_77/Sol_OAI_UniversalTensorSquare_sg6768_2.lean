-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6768
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:53.956487+00:00
-- url     : https://prove2.me/submissions/c5a913c0-6d7b-45ee-b8f6-03b99dbefafc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587
import Theorems.hex_5d.hex_69.Thm_OAI_UniversalTensorSquare_sg1416

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,3,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg587 _root_.OAI.UniversalTensorSquare.sg1416

end UniversalTensorSquare
end
end OAI
