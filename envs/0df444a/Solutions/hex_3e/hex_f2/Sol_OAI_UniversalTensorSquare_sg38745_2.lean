-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38745
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:49.117481+00:00
-- url     : https://prove2.me/submissions/e99adcb4-dc14-48c3-9c1a-e7ea0b47a4a1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_88.hex_1e.Thm_OAI_UniversalTensorSquare_sg17475

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,8,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20505 _root_.OAI.UniversalTensorSquare.sg17475

end UniversalTensorSquare
end
end OAI
