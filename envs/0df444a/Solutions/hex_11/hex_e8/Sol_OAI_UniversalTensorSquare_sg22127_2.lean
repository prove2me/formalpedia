-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22127
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:48:52.190481+00:00
-- url     : https://prove2.me/submissions/2a7c116c-21b0-4a01-b71c-d66a7969db18

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_93.Thm_OAI_UniversalTensorSquare_sg3
import Theorems.hex_8e.hex_db.Thm_OAI_UniversalTensorSquare_sg3964
import Theorems.hex_6a.hex_06.Thm_OAI_UniversalTensorSquare_sg6778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [9,6,6,4,4,3,3,2,2] := by
  have h12 : RowSquare [6,5,2,1,1,1,1,1,1] [5,2,2,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3 _root_.OAI.UniversalTensorSquare.sg3964
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6778

end UniversalTensorSquare
end
end OAI
