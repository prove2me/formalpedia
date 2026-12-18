-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42608
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:04.655368+00:00
-- url     : https://prove2.me/submissions/4bb195b7-0ccd-48ee-ad85-a9f552389e3a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_97.hex_5e.Thm_OAI_UniversalTensorSquare_sg20153

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,12,7,7,5,5,3,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg20153

end UniversalTensorSquare
end
end OAI
