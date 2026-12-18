-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35837
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:29.781523+00:00
-- url     : https://prove2.me/submissions/4ead706c-e5fc-4f2c-a7b4-8898d23b11c3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_84.hex_3d.Thm_OAI_UniversalTensorSquare_sg17576

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,7,7,6,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17576

end UniversalTensorSquare
end
end OAI
