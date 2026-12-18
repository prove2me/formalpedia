-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24110
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:44.960476+00:00
-- url     : https://prove2.me/submissions/80b5b8d5-1695-49d2-8eb2-e9c271ad6a61

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_d9.hex_a2.Thm_OAI_UniversalTensorSquare_sg9759

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,5,4,4,4,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9759

end UniversalTensorSquare
end
end OAI
