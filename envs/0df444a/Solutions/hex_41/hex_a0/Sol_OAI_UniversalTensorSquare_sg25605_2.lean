-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25605
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:44:00.869821+00:00
-- url     : https://prove2.me/submissions/b21f15db-dfdd-43e4-826b-fd7717efbd19

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_ec.Thm_OAI_UniversalTensorSquare_sg10
import Theorems.hex_2f.hex_3d.Thm_OAI_UniversalTensorSquare_sg4748
import Theorems.hex_2c.hex_d1.Thm_OAI_UniversalTensorSquare_sg9169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,4,4,3,2,2,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [6,5,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg10 _root_.OAI.UniversalTensorSquare.sg4748
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9169

end UniversalTensorSquare
end
end OAI
