-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1129
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:31.432461+00:00
-- url     : https://prove2.me/submissions/71a57359-630b-44b3-969b-b292a2e0d116

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_16.Thm_OAI_UniversalTensorSquare_sg42
import Theorems.hex_e3.hex_fc.Thm_OAI_UniversalTensorSquare_sg107

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [2,2,2,1,1,1,1,1] [9,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg42 _root_.OAI.UniversalTensorSquare.sg107

end UniversalTensorSquare
end
end OAI
