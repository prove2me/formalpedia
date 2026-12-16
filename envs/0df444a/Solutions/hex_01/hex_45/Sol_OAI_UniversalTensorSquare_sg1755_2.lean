-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1755
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:40.67248+00:00
-- url     : https://prove2.me/submissions/f9fe7040-533a-480d-8bd2-8da264757df5

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_57.Thm_OAI_UniversalTensorSquare_sg17
import Theorems.hex_e3.hex_77.Thm_OAI_UniversalTensorSquare_sg269

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg17 _root_.OAI.UniversalTensorSquare.sg269

end UniversalTensorSquare
end
end OAI
