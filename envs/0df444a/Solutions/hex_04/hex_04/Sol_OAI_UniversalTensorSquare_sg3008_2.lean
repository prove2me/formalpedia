-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3008
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:19.037844+00:00
-- url     : https://prove2.me/submissions/ae7eb76d-b584-4050-b115-2f7238095c77

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [3,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg373

end UniversalTensorSquare
end
end OAI
