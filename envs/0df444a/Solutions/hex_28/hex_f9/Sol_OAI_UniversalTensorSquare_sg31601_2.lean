-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31601
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:44.930409+00:00
-- url     : https://prove2.me/submissions/a7e8423a-afae-4546-b9ac-89a77718e4ce

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794
import Theorems.hex_56.hex_83.Thm_OAI_UniversalTensorSquare_sg9384

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,9,4,4,4,3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8794 _root_.OAI.UniversalTensorSquare.sg9384

end UniversalTensorSquare
end
end OAI
