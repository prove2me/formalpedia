-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17542
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:35.398397+00:00
-- url     : https://prove2.me/submissions/848d7e01-c88c-4b4d-a22e-431ac808dc88

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c1.hex_10.Thm_OAI_UniversalTensorSquare_sg3581
import Theorems.hex_70.hex_f5.Thm_OAI_UniversalTensorSquare_sg4199

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,6,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3581 _root_.OAI.UniversalTensorSquare.sg4199

end UniversalTensorSquare
end
end OAI
