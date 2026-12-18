-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23399
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:54.330495+00:00
-- url     : https://prove2.me/submissions/295ed881-bac6-4f6e-9d88-7ee329d93569

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_32.hex_b0.Thm_OAI_UniversalTensorSquare_sg19572

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,8,3,2,2,2,2,2,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,2,1,1] [4,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg23 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19572

end UniversalTensorSquare
end
end OAI
