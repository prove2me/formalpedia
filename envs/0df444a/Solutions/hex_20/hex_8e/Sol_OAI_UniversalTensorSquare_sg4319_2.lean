-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:19.983307+00:00
-- url     : https://prove2.me/submissions/c38d7eb6-d0b9-4432-a7d9-7dc9e0751fb4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_9f.Thm_OAI_UniversalTensorSquare_sg306
import Theorems.hex_f8.hex_31.Thm_OAI_UniversalTensorSquare_sg315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,4,3,1,1] [3,3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg306 _root_.OAI.UniversalTensorSquare.sg315

end UniversalTensorSquare
end
end OAI
