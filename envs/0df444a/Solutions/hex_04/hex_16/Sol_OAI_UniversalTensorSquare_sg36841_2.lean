-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36841
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:39.744042+00:00
-- url     : https://prove2.me/submissions/6a2bf5f9-5552-4df3-95ad-b4bf9a1d5ca9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_59.hex_ff.Thm_OAI_UniversalTensorSquare_sg14762
import Theorems.hex_09.hex_75.Thm_OAI_UniversalTensorSquare_sg18286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,7,7,7,3,3,2,1,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [9,5,5,3,3,3,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg14762
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18286

end UniversalTensorSquare
end
end OAI
