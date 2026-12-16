-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6670
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:33.210156+00:00
-- url     : https://prove2.me/submissions/990872c8-8b62-469c-9b6e-1331d90d5376

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a4.hex_b2.Thm_OAI_UniversalTensorSquare_sg940
import Theorems.hex_2c.hex_a3.Thm_OAI_UniversalTensorSquare_sg1038

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,2,1,1,1,1,1,1,1] [5,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg940 _root_.OAI.UniversalTensorSquare.sg1038

end UniversalTensorSquare
end
end OAI
