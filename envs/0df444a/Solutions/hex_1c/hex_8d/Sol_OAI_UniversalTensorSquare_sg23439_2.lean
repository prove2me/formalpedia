-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23439
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:11.355655+00:00
-- url     : https://prove2.me/submissions/02b4ad6c-a02b-4c2e-ae67-437590140a41

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_18.hex_0a.Thm_OAI_UniversalTensorSquare_sg720
import Theorems.hex_ad.hex_3e.Thm_OAI_UniversalTensorSquare_sg6225

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,4,3,2,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1] [11,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg720
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6225

end UniversalTensorSquare
end
end OAI
