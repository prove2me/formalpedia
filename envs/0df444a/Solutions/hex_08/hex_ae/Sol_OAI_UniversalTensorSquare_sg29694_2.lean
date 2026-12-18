-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29694
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:05.227519+00:00
-- url     : https://prove2.me/submissions/902299fc-8045-4d7e-ba9d-e38cd6dd1ae6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_a4.hex_83.Thm_OAI_UniversalTensorSquare_sg10392

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,5,5,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10392

end UniversalTensorSquare
end
end OAI
