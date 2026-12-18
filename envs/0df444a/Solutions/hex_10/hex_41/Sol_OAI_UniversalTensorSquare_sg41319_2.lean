-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:09.216586+00:00
-- url     : https://prove2.me/submissions/585815e0-8687-4165-9a3d-d70651a0077e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_2d.hex_c7.Thm_OAI_UniversalTensorSquare_sg17688

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,9,7,7,6,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17688

end UniversalTensorSquare
end
end OAI
