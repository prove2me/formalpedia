-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36664
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:21.747492+00:00
-- url     : https://prove2.me/submissions/6c54b822-4bbc-48b0-983d-7704e9e1bd5c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917
import Theorems.hex_ee.hex_0f.Thm_OAI_UniversalTensorSquare_sg19694

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,6,5,5,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18917 _root_.OAI.UniversalTensorSquare.sg19694

end UniversalTensorSquare
end
end OAI
