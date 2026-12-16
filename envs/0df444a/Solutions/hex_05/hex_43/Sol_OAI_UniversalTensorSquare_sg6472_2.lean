-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6472
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:32.458666+00:00
-- url     : https://prove2.me/submissions/05fe9839-d71b-4e89-9753-1a1d6f2db0b8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1] [3,3,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3964 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
