-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27156
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:46:56.558804+00:00
-- url     : https://prove2.me/submissions/919cbb80-1d39-4412-b494-9fac6b0ef890

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_bd.hex_9d.Thm_OAI_UniversalTensorSquare_sg71
import Theorems.hex_f4.hex_4c.Thm_OAI_UniversalTensorSquare_sg21119

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,9,5,3,2,2,2,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [5,3,1,1] [4,4,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg71
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg21119

end UniversalTensorSquare
end
end OAI
