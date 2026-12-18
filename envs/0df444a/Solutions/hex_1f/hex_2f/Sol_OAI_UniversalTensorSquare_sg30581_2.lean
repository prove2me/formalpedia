-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30581
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:04:09.807477+00:00
-- url     : https://prove2.me/submissions/3772ee50-9750-4cb2-b0d4-fb85521f366f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_12.hex_19.Thm_OAI_UniversalTensorSquare_sg8446
import Theorems.hex_14.hex_7b.Thm_OAI_UniversalTensorSquare_sg10334

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,6,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8446 _root_.OAI.UniversalTensorSquare.sg10334

end UniversalTensorSquare
end
end OAI
