-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33756
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:22.422824+00:00
-- url     : https://prove2.me/submissions/4a982c1d-de95-4961-bbbb-33907f110c35

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_df.hex_6b.Thm_OAI_UniversalTensorSquare_sg20504
import Theorems.hex_80.hex_0e.Thm_OAI_UniversalTensorSquare_sg17310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,8,3,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20504 _root_.OAI.UniversalTensorSquare.sg17310

end UniversalTensorSquare
end
end OAI
