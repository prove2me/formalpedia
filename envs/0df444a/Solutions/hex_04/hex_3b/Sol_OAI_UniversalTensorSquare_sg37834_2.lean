-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37834
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:07.857606+00:00
-- url     : https://prove2.me/submissions/aff6f83a-97e3-45ba-b67e-4fd448851535

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_cb.Thm_OAI_UniversalTensorSquare_sg31942
import Theorems.hex_f2.hex_cc.Thm_OAI_UniversalTensorSquare_sg5716

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,6,6,6,5,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg31942 _root_.OAI.UniversalTensorSquare.sg5716

end UniversalTensorSquare
end
end OAI
