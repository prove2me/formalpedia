-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5397
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:51.162782+00:00
-- url     : https://prove2.me/submissions/828afa59-3479-48c1-a429-8c91bd2e2bd0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f9.hex_30.Thm_OAI_UniversalTensorSquare_sg377
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,1,1,1,1,1,1,1,1,1] [5,5,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg377 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
