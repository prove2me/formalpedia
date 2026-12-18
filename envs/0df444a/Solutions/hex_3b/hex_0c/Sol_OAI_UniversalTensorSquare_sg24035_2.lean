-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24035
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:00.857895+00:00
-- url     : https://prove2.me/submissions/5b66680e-1aae-4bb9-9945-3db53298e1e2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747
import Theorems.hex_52.hex_1f.Thm_OAI_UniversalTensorSquare_sg9215

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,4,4,4,2,2,2] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [5,5,3,3,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg4747
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9215

end UniversalTensorSquare
end
end OAI
