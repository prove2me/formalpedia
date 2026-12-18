-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4346
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:26:47.281912+00:00
-- url     : https://prove2.me/submissions/5c3685d0-3a5c-4c47-8730-f80740b1551a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_87.hex_dd.Thm_OAI_UniversalTensorSquare_sg232

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [2,1,1,1,1,1,1,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg232

end UniversalTensorSquare
end
end OAI
