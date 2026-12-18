-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12231
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:59.643364+00:00
-- url     : https://prove2.me/submissions/6adb9ad0-5990-4db3-b951-9cbff10ef4c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_c3.hex_94.Thm_OAI_UniversalTensorSquare_sg2061

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,4,3,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg2061

end UniversalTensorSquare
end
end OAI
