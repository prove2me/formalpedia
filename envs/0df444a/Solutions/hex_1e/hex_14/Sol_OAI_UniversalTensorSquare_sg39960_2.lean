-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39960
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:09.396481+00:00
-- url     : https://prove2.me/submissions/bd1828bd-d93d-4033-abcd-b5cfb114d26e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_dc.hex_1d.Thm_OAI_UniversalTensorSquare_sg20649
import Theorems.hex_22.hex_b1.Thm_OAI_UniversalTensorSquare_sg16705

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,7,4,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20649 _root_.OAI.UniversalTensorSquare.sg16705

end UniversalTensorSquare
end
end OAI
