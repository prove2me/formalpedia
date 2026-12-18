-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39424
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:32:09.329786+00:00
-- url     : https://prove2.me/submissions/c8b1a753-3da7-4f0f-89ef-a6376cd9264f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_f4.Thm_OAI_UniversalTensorSquare_sg275
import Theorems.hex_30.hex_d6.Thm_OAI_UniversalTensorSquare_sg18913
import Theorems.hex_50.hex_65.Thm_OAI_UniversalTensorSquare_sg11210

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,5,5,4,2,2,2,1,1,1] := by
  have h12 : RowSquare [10,8,5,4,3,2,1,1,1,1,1,1,1] [6,6,4,4,3,3,3,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg275 _root_.OAI.UniversalTensorSquare.sg18913
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg11210

end UniversalTensorSquare
end
end OAI
