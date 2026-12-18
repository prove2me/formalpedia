-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25462
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:12.174113+00:00
-- url     : https://prove2.me/submissions/54bf2b3c-1d0b-4a28-8bb6-8afa6c5a8f1f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_a3.hex_75.Thm_OAI_UniversalTensorSquare_sg10410

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,5,4,4,3,3,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10410

end UniversalTensorSquare
end
end OAI
