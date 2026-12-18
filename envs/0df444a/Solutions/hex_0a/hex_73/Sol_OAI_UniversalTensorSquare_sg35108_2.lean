-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35108
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:06.174272+00:00
-- url     : https://prove2.me/submissions/9bd4c23b-7d6e-4d1e-9b93-1440a20bcd81

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_01.hex_78.Thm_OAI_UniversalTensorSquare_sg20749
import Theorems.hex_13.hex_1f.Thm_OAI_UniversalTensorSquare_sg16253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,8,8,5,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20749 _root_.OAI.UniversalTensorSquare.sg16253

end UniversalTensorSquare
end
end OAI
