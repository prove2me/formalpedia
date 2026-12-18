-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9559
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:54:23.551365+00:00
-- url     : https://prove2.me/submissions/968ad14a-9eb3-4e18-9cb3-6eace186bf20

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_31.Thm_OAI_UniversalTensorSquare_sg1419
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [6,5,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1419 _root_.OAI.UniversalTensorSquare.sg1338

end UniversalTensorSquare
end
end OAI
