-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg14134
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:53:36.814386+00:00
-- url     : https://prove2.me/submissions/cd842826-4e16-4e1a-a2b1-957d3f462fd5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5b.hex_bc.Thm_OAI_UniversalTensorSquare_sg2962
import Theorems.hex_22.hex_c9.Thm_OAI_UniversalTensorSquare_sg2293

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,2,2,1,1,1,1,1,1,1,1,1] [6,6,5,5,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2962 _root_.OAI.UniversalTensorSquare.sg2293

end UniversalTensorSquare
end
end OAI
