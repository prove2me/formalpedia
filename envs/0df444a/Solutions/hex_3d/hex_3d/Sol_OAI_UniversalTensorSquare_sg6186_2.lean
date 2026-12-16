-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6186
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:43.488478+00:00
-- url     : https://prove2.me/submissions/3209200a-161c-4a43-b8fa-bcc506d3e015

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [4,3,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg587 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
