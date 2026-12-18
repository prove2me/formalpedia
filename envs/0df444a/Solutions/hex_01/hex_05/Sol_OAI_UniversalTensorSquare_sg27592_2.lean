-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27592
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:44.466824+00:00
-- url     : https://prove2.me/submissions/06dafa30-c22b-4bac-b9ce-290025b449e2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_af.hex_b6.Thm_OAI_UniversalTensorSquare_sg10247

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,9,5,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10247

end UniversalTensorSquare
end
end OAI
