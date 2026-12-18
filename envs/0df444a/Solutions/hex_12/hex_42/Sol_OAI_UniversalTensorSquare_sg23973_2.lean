-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23973
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:23.311296+00:00
-- url     : https://prove2.me/submissions/9ca6e52b-9610-40f1-9edf-6e57646eb187

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1e.hex_c7.Thm_OAI_UniversalTensorSquare_sg11737
import Theorems.hex_af.hex_a5.Thm_OAI_UniversalTensorSquare_sg6398

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,6,6,6,4,4,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11737 _root_.OAI.UniversalTensorSquare.sg6398

end UniversalTensorSquare
end
end OAI
