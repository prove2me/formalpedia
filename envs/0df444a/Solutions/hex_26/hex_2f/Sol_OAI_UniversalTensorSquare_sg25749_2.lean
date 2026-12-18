-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25749
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:54.508396+00:00
-- url     : https://prove2.me/submissions/ec23759e-22dd-4ffc-8965-c0f06efe225c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_07.Thm_OAI_UniversalTensorSquare_sg8465
import Theorems.hex_42.hex_78.Thm_OAI_UniversalTensorSquare_sg10398

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,4,3,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8465 _root_.OAI.UniversalTensorSquare.sg10398

end UniversalTensorSquare
end
end OAI
