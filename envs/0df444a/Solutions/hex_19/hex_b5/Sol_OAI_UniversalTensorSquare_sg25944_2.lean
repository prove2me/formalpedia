-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25944
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:31:36.972492+00:00
-- url     : https://prove2.me/submissions/d8cc55e0-0924-4e12-95cc-2a857a2286c0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_0f.hex_99.Thm_OAI_UniversalTensorSquare_sg8526
import Theorems.hex_fe.hex_36.Thm_OAI_UniversalTensorSquare_sg10131

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,7,3,3,3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8526 _root_.OAI.UniversalTensorSquare.sg10131

end UniversalTensorSquare
end
end OAI
