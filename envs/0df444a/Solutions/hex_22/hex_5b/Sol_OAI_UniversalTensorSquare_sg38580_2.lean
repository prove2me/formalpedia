-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38580
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:58.072535+00:00
-- url     : https://prove2.me/submissions/eae0aa61-01b9-4111-b411-cad940c8222b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_5d.hex_36.Thm_OAI_UniversalTensorSquare_sg17464

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,7,4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17464

end UniversalTensorSquare
end
end OAI
