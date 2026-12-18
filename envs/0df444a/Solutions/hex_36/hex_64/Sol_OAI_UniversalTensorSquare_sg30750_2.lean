-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30750
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:43:46.741292+00:00
-- url     : https://prove2.me/submissions/f548b9f0-acf0-4916-b02a-857ff1edae54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_30.hex_15.Thm_OAI_UniversalTensorSquare_sg10105
import Theorems.hex_ec.hex_77.Thm_OAI_UniversalTensorSquare_sg6910

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,3,3,3,3,3,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [6,5,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg10105
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6910

end UniversalTensorSquare
end
end OAI
