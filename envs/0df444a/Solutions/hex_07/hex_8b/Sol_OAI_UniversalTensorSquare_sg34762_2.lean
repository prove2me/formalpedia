-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34762
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:43.203794+00:00
-- url     : https://prove2.me/submissions/88c8eb56-9354-4eda-884b-2792032705ff

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_18.Thm_OAI_UniversalTensorSquare_sg20525
import Theorems.hex_7a.hex_ce.Thm_OAI_UniversalTensorSquare_sg17320

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,6,6,5,4,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20525 _root_.OAI.UniversalTensorSquare.sg17320

end UniversalTensorSquare
end
end OAI
