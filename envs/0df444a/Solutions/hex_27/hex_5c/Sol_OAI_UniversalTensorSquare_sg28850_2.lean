-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28850
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:37.473337+00:00
-- url     : https://prove2.me/submissions/666b0c94-9170-4d9a-a2b5-ebc1fef6cd00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7a.hex_05.Thm_OAI_UniversalTensorSquare_sg8429
import Theorems.hex_2e.hex_7b.Thm_OAI_UniversalTensorSquare_sg10401

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,5,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8429 _root_.OAI.UniversalTensorSquare.sg10401

end UniversalTensorSquare
end
end OAI
