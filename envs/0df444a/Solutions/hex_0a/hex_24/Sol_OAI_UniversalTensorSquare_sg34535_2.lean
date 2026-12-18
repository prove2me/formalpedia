-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34535
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:19.794734+00:00
-- url     : https://prove2.me/submissions/4127b687-1fe2-4b05-be02-9b6b0e88b67d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_04.hex_ae.Thm_OAI_UniversalTensorSquare_sg14467
import Theorems.hex_3a.hex_e4.Thm_OAI_UniversalTensorSquare_sg271
import Theorems.hex_08.hex_68.Thm_OAI_UniversalTensorSquare_sg14134

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,10,6,3,3,2,1,1,1,1,1,1] := by
  have h12 : RowSquare [10,8,4,3,2,1,1,1,1,1,1,1,1] [5,5,5,5,3,2,2,2,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14467 _root_.OAI.UniversalTensorSquare.sg271
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg14134

end UniversalTensorSquare
end
end OAI
