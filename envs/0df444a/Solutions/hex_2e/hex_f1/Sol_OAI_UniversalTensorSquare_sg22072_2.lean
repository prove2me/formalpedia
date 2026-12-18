-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22072
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:23:19.394614+00:00
-- url     : https://prove2.me/submissions/caaa98bf-60d3-449b-ac52-6d03b391045e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_d1.hex_7c.Thm_OAI_UniversalTensorSquare_sg6822

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,8,6,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6409 _root_.OAI.UniversalTensorSquare.sg6822

end UniversalTensorSquare
end
end OAI
