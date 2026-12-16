-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4074
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:20.974946+00:00
-- url     : https://prove2.me/submissions/5ad4c228-77d7-43cc-b4bf-92f083e8fc43

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_0e.Thm_OAI_UniversalTensorSquare_sg248
import Theorems.hex_6d.hex_d3.Thm_OAI_UniversalTensorSquare_sg339

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg248 _root_.OAI.UniversalTensorSquare.sg339

end UniversalTensorSquare
end
end OAI
