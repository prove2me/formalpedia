-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24451
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:53.145279+00:00
-- url     : https://prove2.me/submissions/43d12aab-98fc-4160-acc5-2ac0fe07b6e5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_72.hex_f7.Thm_OAI_UniversalTensorSquare_sg5533
import Theorems.hex_81.hex_1a.Thm_OAI_UniversalTensorSquare_sg9474

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,7,5,3,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,6,2,1,1,1,1,1,1,1] [7,3,3,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg5533
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9474

end UniversalTensorSquare
end
end OAI
