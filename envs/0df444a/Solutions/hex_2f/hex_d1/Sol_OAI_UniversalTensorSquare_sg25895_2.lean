-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25895
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:36.949107+00:00
-- url     : https://prove2.me/submissions/115827a0-3910-4699-8901-686ae8957ccd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_0f.Thm_OAI_UniversalTensorSquare_sg8484
import Theorems.hex_a8.hex_6d.Thm_OAI_UniversalTensorSquare_sg10253

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,6,6,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8484 _root_.OAI.UniversalTensorSquare.sg10253

end UniversalTensorSquare
end
end OAI
