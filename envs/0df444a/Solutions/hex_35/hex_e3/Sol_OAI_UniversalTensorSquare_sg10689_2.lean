-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10689
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:49:59.903636+00:00
-- url     : https://prove2.me/submissions/7323e3cb-0ace-4b11-a119-97a0b67e774d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_91.Thm_OAI_UniversalTensorSquare_sg1750
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [6,5,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1750 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
