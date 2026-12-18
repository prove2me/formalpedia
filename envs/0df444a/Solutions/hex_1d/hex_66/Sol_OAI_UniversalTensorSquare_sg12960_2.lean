-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12960
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:34.194577+00:00
-- url     : https://prove2.me/submissions/eca59362-4731-441e-896d-d5ef6c9ea2f2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_a9.Thm_OAI_UniversalTensorSquare_sg2100
import Theorems.hex_6b.hex_41.Thm_OAI_UniversalTensorSquare_sg2072

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,2,2,1] [3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2100 _root_.OAI.UniversalTensorSquare.sg2072

end UniversalTensorSquare
end
end OAI
