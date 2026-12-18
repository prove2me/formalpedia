-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21972
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:49:08.056682+00:00
-- url     : https://prove2.me/submissions/88f63e3e-4dd7-48a0-ab7b-61943bec676d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_81.hex_17.Thm_OAI_UniversalTensorSquare_sg5299
import Theorems.hex_3d.hex_3d.Thm_OAI_UniversalTensorSquare_sg6186

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,6,6,4,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,4,3,2,1,1,1,1,1] [8,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg5299
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6186

end UniversalTensorSquare
end
end OAI
