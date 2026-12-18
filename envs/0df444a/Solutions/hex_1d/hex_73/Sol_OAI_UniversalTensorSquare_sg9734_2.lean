-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9734
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:55.911785+00:00
-- url     : https://prove2.me/submissions/cbb9e127-b78f-4440-bc28-c1f1b5826158

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_25.hex_ae.Thm_OAI_UniversalTensorSquare_sg1377
import Theorems.hex_f1.hex_24.Thm_OAI_UniversalTensorSquare_sg1329

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,5,3,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1377 _root_.OAI.UniversalTensorSquare.sg1329

end UniversalTensorSquare
end
end OAI
