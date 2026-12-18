-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32930
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:10.135092+00:00
-- url     : https://prove2.me/submissions/8068b3f2-970c-4c3c-9246-965abac49c4a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_62.Thm_OAI_UniversalTensorSquare_sg20710
import Theorems.hex_c4.hex_37.Thm_OAI_UniversalTensorSquare_sg16254

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,6,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20710 _root_.OAI.UniversalTensorSquare.sg16254

end UniversalTensorSquare
end
end OAI
