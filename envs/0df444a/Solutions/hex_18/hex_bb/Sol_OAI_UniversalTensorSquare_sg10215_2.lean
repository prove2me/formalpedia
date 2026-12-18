-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10215
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:57.691505+00:00
-- url     : https://prove2.me/submissions/41553211-9800-4d49-bb49-ec7ae25a44a3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,3,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1330 _root_.OAI.UniversalTensorSquare.sg1334

end UniversalTensorSquare
end
end OAI
