-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40130
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:12.369836+00:00
-- url     : https://prove2.me/submissions/9f22342d-778c-4247-9d66-1b61cfeeb095

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_a0.hex_fc.Thm_OAI_UniversalTensorSquare_sg20152

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,5,4,4,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18911 _root_.OAI.UniversalTensorSquare.sg20152

end UniversalTensorSquare
end
end OAI
