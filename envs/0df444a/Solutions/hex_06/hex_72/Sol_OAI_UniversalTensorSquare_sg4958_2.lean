-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4958
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:48.595557+00:00
-- url     : https://prove2.me/submissions/fb5f6c3e-e1d9-49c9-9f2a-a421bcca5b02

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_3c.hex_47.Thm_OAI_UniversalTensorSquare_sg194
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1,1,1] [4,4,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg194 _root_.OAI.UniversalTensorSquare.sg892

end UniversalTensorSquare
end
end OAI
