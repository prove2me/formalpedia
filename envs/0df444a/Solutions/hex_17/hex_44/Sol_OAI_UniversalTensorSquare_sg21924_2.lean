-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21924
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:23.459871+00:00
-- url     : https://prove2.me/submissions/08d2b9ee-28aa-4748-8b1c-eea6129d0700

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_bb.hex_d5.Thm_OAI_UniversalTensorSquare_sg6305
import Theorems.hex_1e.hex_55.Thm_OAI_UniversalTensorSquare_sg7359

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,5,5,4,4,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6305 _root_.OAI.UniversalTensorSquare.sg7359

end UniversalTensorSquare
end
end OAI
