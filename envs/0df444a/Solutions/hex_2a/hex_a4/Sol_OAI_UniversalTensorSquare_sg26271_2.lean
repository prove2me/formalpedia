-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26271
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:37:18.966803+00:00
-- url     : https://prove2.me/submissions/344423be-95fd-45a0-a861-0f3dc3c38495

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_34.hex_2e.Thm_OAI_UniversalTensorSquare_sg5436
import Theorems.hex_ae.hex_91.Thm_OAI_UniversalTensorSquare_sg9170

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,5,5,4,4,3,2,1,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [7,4,3,3,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg5436
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9170

end UniversalTensorSquare
end
end OAI
