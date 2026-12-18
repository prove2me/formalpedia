-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41533
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:31:43.93552+00:00
-- url     : https://prove2.me/submissions/bbdf6943-04d5-474a-ba76-058e662e6752

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838
import Theorems.hex_40.hex_28.Thm_OAI_UniversalTensorSquare_sg20316
import Theorems.hex_1c.hex_16.Thm_OAI_UniversalTensorSquare_sg8069

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,6,6,6,6,4,3,2,2,2,1,1] := by
  have h12 : RowSquare [12,10,4,3,2,1,1,1,1,1,1,1,1,1,1] [5,5,4,4,4,4,4,3,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg838 _root_.OAI.UniversalTensorSquare.sg20316
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8069

end UniversalTensorSquare
end
end OAI
