-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:57.431125+00:00
-- url     : https://prove2.me/submissions/c18d6601-55a3-4b7d-b7bf-d6324c5c036f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_f4.hex_16.Thm_OAI_UniversalTensorSquare_sg459

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,3,2,2,1,1] [4,4,4,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg459

end UniversalTensorSquare
end
end OAI
