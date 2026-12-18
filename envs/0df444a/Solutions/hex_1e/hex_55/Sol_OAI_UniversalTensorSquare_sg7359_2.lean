-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7359
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:41:36.776488+00:00
-- url     : https://prove2.me/submissions/fce6f9dd-6ac3-4070-85b2-e9f1cfdec4cf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ee.hex_42.Thm_OAI_UniversalTensorSquare_sg892
import Theorems.hex_f9.hex_fb.Thm_OAI_UniversalTensorSquare_sg1040

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg892 _root_.OAI.UniversalTensorSquare.sg1040

end UniversalTensorSquare
end
end OAI
