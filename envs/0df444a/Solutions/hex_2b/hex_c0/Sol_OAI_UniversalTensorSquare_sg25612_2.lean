-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25612
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:48.34936+00:00
-- url     : https://prove2.me/submissions/642a478a-8ee3-4e4d-96b4-5488b12eec04

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e5.hex_56.Thm_OAI_UniversalTensorSquare_sg1
import Theorems.hex_18.hex_ac.Thm_OAI_UniversalTensorSquare_sg6942
import Theorems.hex_16.hex_06.Thm_OAI_UniversalTensorSquare_sg8415

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,5,2,2,2,2,2,1] := by
  have h12 : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [7,4,4,4,3] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1 _root_.OAI.UniversalTensorSquare.sg6942
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8415

end UniversalTensorSquare
end
end OAI
