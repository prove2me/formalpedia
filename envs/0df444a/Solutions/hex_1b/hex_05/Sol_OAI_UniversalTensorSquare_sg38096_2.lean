-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38096
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:47:54.944803+00:00
-- url     : https://prove2.me/submissions/4fa8e9f4-4a66-48c2-82fc-477eeb67a4b8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_8b.hex_92.Thm_OAI_UniversalTensorSquare_sg15610
import Theorems.hex_9c.hex_40.Thm_OAI_UniversalTensorSquare_sg19206

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,7,6,4,4,4,2,2,2,1] := by
  have h12 : RowSquare [8,6,3,3,2,2,1,1,1,1,1,1,1] [5,4,3,3,3,3,2,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg15610
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg19206

end UniversalTensorSquare
end
end OAI
