-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9561
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:23.909487+00:00
-- url     : https://prove2.me/submissions/c54f5222-bebe-4f75-98b4-78642fa2cfb9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c1.hex_10.Thm_OAI_UniversalTensorSquare_sg3581
import Theorems.hex_bc.hex_b5.Thm_OAI_UniversalTensorSquare_sg180

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,5,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3581 _root_.OAI.UniversalTensorSquare.sg180

end UniversalTensorSquare
end
end OAI
