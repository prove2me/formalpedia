-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:35.721588+00:00
-- url     : https://prove2.me/submissions/86a87ca6-7771-44a4-a54f-5caca9c86f9f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_90.hex_42.Thm_OAI_UniversalTensorSquare_sg6119
import Theorems.hex_34.hex_d5.Thm_OAI_UniversalTensorSquare_sg9944

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,4,3,3,3,3,3,3,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [6,4,4,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6119
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9944

end UniversalTensorSquare
end
end OAI
