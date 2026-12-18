-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9859
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:59:29.484365+00:00
-- url     : https://prove2.me/submissions/a3064e39-f8e3-40c6-bba7-15f0cb936810

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_dc.hex_1e.Thm_OAI_UniversalTensorSquare_sg1339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [6,6,4,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1339

end UniversalTensorSquare
end
end OAI
