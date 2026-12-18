-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10228
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:01:58.873485+00:00
-- url     : https://prove2.me/submissions/96bbd757-56d7-4efb-a192-dd118d931fc2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_81.hex_23.Thm_OAI_UniversalTensorSquare_sg1331
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [5,4,4,4,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1331 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
