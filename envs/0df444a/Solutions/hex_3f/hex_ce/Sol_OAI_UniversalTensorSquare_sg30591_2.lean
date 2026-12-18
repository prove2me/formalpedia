-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg30591
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:22.165869+00:00
-- url     : https://prove2.me/submissions/6a36769c-ec2a-42f8-a76b-020968aa0c85

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ec.hex_42.Thm_OAI_UniversalTensorSquare_sg5129
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,8,7,7,3,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [9,2,2,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5129 _root_.OAI.UniversalTensorSquare.sg15
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8535

end UniversalTensorSquare
end
end OAI
