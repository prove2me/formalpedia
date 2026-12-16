-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg589
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:17.230843+00:00
-- url     : https://prove2.me/submissions/e2422aa2-a935-49f9-a30e-281e0c9fe156

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_fd.hex_6a.Thm_OAI_UniversalTensorSquare_sg137

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,1,1,1,1] [2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg137

end UniversalTensorSquare
end
end OAI
