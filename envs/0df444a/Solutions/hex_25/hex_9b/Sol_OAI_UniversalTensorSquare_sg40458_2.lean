-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:51.702015+00:00
-- url     : https://prove2.me/submissions/729ff8d7-36a2-4d7b-bbaa-a2779f24541a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8e.hex_a9.Thm_OAI_UniversalTensorSquare_sg20640
import Theorems.hex_50.hex_d1.Thm_OAI_UniversalTensorSquare_sg16805

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,7,7,6,5,5,5,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20640 _root_.OAI.UniversalTensorSquare.sg16805

end UniversalTensorSquare
end
end OAI
