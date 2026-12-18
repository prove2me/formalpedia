-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20498
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.073547+00:00
-- url     : https://prove2.me/submissions/948fec94-ed83-42bc-a988-246f73361619

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_fb.Thm_OAI_UniversalTensorSquare_sg4846
import Theorems.hex_54.hex_f8.Thm_OAI_UniversalTensorSquare_sg2702

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,2,2,2,2,1,1,1,1,1,1,1] [4,4,3,3,3,3,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4846 _root_.OAI.UniversalTensorSquare.sg2702

end UniversalTensorSquare
end
end OAI
