-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10617
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:52.478561+00:00
-- url     : https://prove2.me/submissions/14923466-6b43-4d5f-b490-82236f6dd79e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d6.hex_ba.Thm_OAI_UniversalTensorSquare_sg2260
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [5,3,3,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2260 _root_.OAI.UniversalTensorSquare.sg587

end UniversalTensorSquare
end
end OAI
