-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6401
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:31.818095+00:00
-- url     : https://prove2.me/submissions/c5e9ebfb-a6eb-41a2-bbb3-7091d4fd66c7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1] [4,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg587 _root_.OAI.UniversalTensorSquare.sg889

end UniversalTensorSquare
end
end OAI
