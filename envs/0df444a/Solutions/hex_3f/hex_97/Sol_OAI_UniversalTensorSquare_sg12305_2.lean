-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12305
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:32.935523+00:00
-- url     : https://prove2.me/submissions/0ffbf681-436f-438e-b101-6fda9832890b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_20.Thm_OAI_UniversalTensorSquare_sg2587
import Theorems.hex_9f.hex_5c.Thm_OAI_UniversalTensorSquare_sg776

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [9,6,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2587 _root_.OAI.UniversalTensorSquare.sg776

end UniversalTensorSquare
end
end OAI
