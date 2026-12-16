-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4748
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:51.900094+00:00
-- url     : https://prove2.me/submissions/379544b6-9baf-4748-8c0b-7860f425e8e0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_50.Thm_OAI_UniversalTensorSquare_sg179
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,1,1,1,1,1,1,1,1] [4,3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg179 _root_.OAI.UniversalTensorSquare.sg1000

end UniversalTensorSquare
end
end OAI
