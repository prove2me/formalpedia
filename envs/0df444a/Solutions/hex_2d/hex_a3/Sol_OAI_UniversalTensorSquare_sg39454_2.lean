-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39454
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:13.479535+00:00
-- url     : https://prove2.me/submissions/d86b9ddc-82d1-4be5-af99-17553e8abe2c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_92.hex_19.Thm_OAI_UniversalTensorSquare_sg17524

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,8,6,5,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17524

end UniversalTensorSquare
end
end OAI
