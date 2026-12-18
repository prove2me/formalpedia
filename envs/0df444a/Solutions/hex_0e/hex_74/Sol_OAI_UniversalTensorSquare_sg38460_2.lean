-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38460
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:24.939546+00:00
-- url     : https://prove2.me/submissions/09a75662-570e-49dd-ab78-626f90e44402

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_00.hex_95.Thm_OAI_UniversalTensorSquare_sg165
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_46.hex_0a.Thm_OAI_UniversalTensorSquare_sg12575

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,6,6,6,3,3,2,2,1,1,1] := by
  have h12 : RowSquare [10,9,4,3,2,2,1,1,1,1,1,1,1] [6,5,4,4,4,4,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg165 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg12575

end UniversalTensorSquare
end
end OAI
