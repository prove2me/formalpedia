-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29723
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:25.7836+00:00
-- url     : https://prove2.me/submissions/08d18f09-47d3-41c8-8e5f-94ccebc346ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_49.hex_50.Thm_OAI_UniversalTensorSquare_sg10376

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,6,6,3,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10376

end UniversalTensorSquare
end
end OAI
