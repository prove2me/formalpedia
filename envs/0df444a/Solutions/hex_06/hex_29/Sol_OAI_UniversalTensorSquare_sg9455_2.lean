-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9455
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:22.867449+00:00
-- url     : https://prove2.me/submissions/7c7fbfa6-3f69-451e-a00a-b5c2a29d5c5f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_01.hex_45.Thm_OAI_UniversalTensorSquare_sg1755
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [4,4,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1755 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
