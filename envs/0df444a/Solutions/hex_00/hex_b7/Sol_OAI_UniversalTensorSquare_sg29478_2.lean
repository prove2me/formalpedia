-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29478
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:49:38.350806+00:00
-- url     : https://prove2.me/submissions/2f90b67f-693a-4bef-ae7f-db8fac432f26

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_21.hex_1a.Thm_OAI_UniversalTensorSquare_sg6004
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_39.hex_40.Thm_OAI_UniversalTensorSquare_sg8535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,3,3,3,3,3,1] := by
  have h12 : RowSquare [6,5,3,2,1,1,1,1,1,1] [6,6,6,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6004 _root_.OAI.UniversalTensorSquare.sg4
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8535

end UniversalTensorSquare
end
end OAI
