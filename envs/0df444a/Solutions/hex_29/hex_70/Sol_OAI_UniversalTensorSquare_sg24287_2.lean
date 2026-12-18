-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24287
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:24.322643+00:00
-- url     : https://prove2.me/submissions/686b56b6-b1af-47d0-b5a4-3ef07f5e1cfd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535
import Theorems.hex_2e.hex_30.Thm_OAI_UniversalTensorSquare_sg10094

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,5,5,5,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8535 _root_.OAI.UniversalTensorSquare.sg10094

end UniversalTensorSquare
end
end OAI
