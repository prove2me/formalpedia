-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:47:07.724483+00:00
-- url     : https://prove2.me/submissions/6a5b0bbb-5dbd-471e-84ab-05d66b5463ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_98.hex_ed.Thm_OAI_UniversalTensorSquare_sg877
import Theorems.hex_a5.hex_53.Thm_OAI_UniversalTensorSquare_sg15525

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,4,4,2,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,1,1] [4,3,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg877
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg15525

end UniversalTensorSquare
end
end OAI
