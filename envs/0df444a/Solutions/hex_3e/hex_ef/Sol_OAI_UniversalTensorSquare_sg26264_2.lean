-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26264
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:05.548371+00:00
-- url     : https://prove2.me/submissions/6f3a6602-3f70-4145-9976-acd193514462

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_52.hex_20.Thm_OAI_UniversalTensorSquare_sg10368

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,5,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10368

end UniversalTensorSquare
end
end OAI
