-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11913
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:46.701663+00:00
-- url     : https://prove2.me/submissions/31ca8951-5aad-4e5e-b276-cb3401978b77

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f1.hex_b4.Thm_OAI_UniversalTensorSquare_sg808
import Theorems.hex_d8.hex_c7.Thm_OAI_UniversalTensorSquare_sg2569

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,4,2,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg808 _root_.OAI.UniversalTensorSquare.sg2569

end UniversalTensorSquare
end
end OAI
