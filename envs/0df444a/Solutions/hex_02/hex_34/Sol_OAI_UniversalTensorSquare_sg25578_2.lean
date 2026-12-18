-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25578
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:51:21.159202+00:00
-- url     : https://prove2.me/submissions/303d355a-9fad-4c5f-a297-da14677d6b1e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_3b.hex_ea.Thm_OAI_UniversalTensorSquare_sg5236
import Theorems.hex_1d.hex_69.Thm_OAI_UniversalTensorSquare_sg11268

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,5,4,4,2,1,1] := by
  have h12 : RowSquare [6,4,2,2,1,1,1,1,1,1] [5,3,3,2,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg5236
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11268

end UniversalTensorSquare
end
end OAI
