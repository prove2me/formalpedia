-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12144
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:03.851698+00:00
-- url     : https://prove2.me/submissions/c8d0fe6a-bb8f-4453-be09-281fc535c9b8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e2.hex_e1.Thm_OAI_UniversalTensorSquare_sg2583
import Theorems.hex_26.hex_bd.Thm_OAI_UniversalTensorSquare_sg767

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,4,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2583 _root_.OAI.UniversalTensorSquare.sg767

end UniversalTensorSquare
end
end OAI
