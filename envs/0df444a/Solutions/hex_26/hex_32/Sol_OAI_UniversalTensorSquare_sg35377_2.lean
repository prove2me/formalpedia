-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35377
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:09.568472+00:00
-- url     : https://prove2.me/submissions/76602c72-22b0-46b3-9007-38550eb68189

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b4.hex_e2.Thm_OAI_UniversalTensorSquare_sg20651
import Theorems.hex_92.hex_25.Thm_OAI_UniversalTensorSquare_sg16690

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,10,10,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20651 _root_.OAI.UniversalTensorSquare.sg16690

end UniversalTensorSquare
end
end OAI
