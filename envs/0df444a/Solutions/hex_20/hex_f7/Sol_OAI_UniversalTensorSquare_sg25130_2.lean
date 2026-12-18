-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25130
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:41:08.886541+00:00
-- url     : https://prove2.me/submissions/40a26208-b6bb-47e6-b801-27b03299e30f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ce.hex_d5.Thm_OAI_UniversalTensorSquare_sg5275
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35
import Theorems.hex_ec.hex_77.Thm_OAI_UniversalTensorSquare_sg6910

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,4,3,2,2,2,2,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [9,5,3,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5275 _root_.OAI.UniversalTensorSquare.sg35
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6910

end UniversalTensorSquare
end
end OAI
