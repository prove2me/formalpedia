-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:49.734484+00:00
-- url     : https://prove2.me/submissions/862462da-abba-4d55-8d6e-5672f139dc3c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_fa.hex_85.Thm_OAI_UniversalTensorSquare_sg17329

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,11,8,6,5,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17329

end UniversalTensorSquare
end
end OAI
