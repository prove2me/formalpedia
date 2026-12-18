-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:07.727653+00:00
-- url     : https://prove2.me/submissions/92a577cd-9561-42bd-b37b-4572145d9712

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_63.hex_99.Thm_OAI_UniversalTensorSquare_sg18069

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,7,6,6,6,6,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18069

end UniversalTensorSquare
end
end OAI
