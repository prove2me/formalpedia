-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28954
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:16.752155+00:00
-- url     : https://prove2.me/submissions/3184fde0-fef8-4aba-9d07-63125e77baf3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_46.hex_39.Thm_OAI_UniversalTensorSquare_sg6563
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,6,4,4,3,3,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,4,4,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6563
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8794

end UniversalTensorSquare
end
end OAI
