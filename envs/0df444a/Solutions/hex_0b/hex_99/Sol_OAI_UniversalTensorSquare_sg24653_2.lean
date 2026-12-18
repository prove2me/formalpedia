-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24653
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:37.8099+00:00
-- url     : https://prove2.me/submissions/997b5195-4d65-4ca3-9193-5f9051952afa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_2d.hex_dc.Thm_OAI_UniversalTensorSquare_sg7250
import Theorems.hex_6b.hex_37.Thm_OAI_UniversalTensorSquare_sg5854

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,6,2,2,2,2,2,2,1,1,1] := by
  have h12 : RowSquare [8,6,2,2,1,1,1,1,1,1] [7,7,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg7250
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg5854

end UniversalTensorSquare
end
end OAI
