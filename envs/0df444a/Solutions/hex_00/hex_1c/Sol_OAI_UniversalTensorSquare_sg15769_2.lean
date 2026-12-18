-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg15769
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:10.061383+00:00
-- url     : https://prove2.me/submissions/ddd52811-16d3-45c6-ae15-1b07b3326068

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_3b.Thm_OAI_UniversalTensorSquare_sg4401
import Theorems.hex_a3.hex_ac.Thm_OAI_UniversalTensorSquare_sg3420

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,4,4,3,2,1,1,1,1,1,1,1,1,1] [7,7,6,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4401 _root_.OAI.UniversalTensorSquare.sg3420

end UniversalTensorSquare
end
end OAI
