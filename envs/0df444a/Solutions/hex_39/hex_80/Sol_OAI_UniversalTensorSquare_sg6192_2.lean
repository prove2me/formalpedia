-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6192
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:43.65683+00:00
-- url     : https://prove2.me/submissions/7be23c94-995d-4d79-8c07-60aedb8550c2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1] [4,4,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg588 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
