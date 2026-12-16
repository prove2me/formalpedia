-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:24.440105+00:00
-- url     : https://prove2.me/submissions/fc31d730-85ec-4395-9098-03b22017b359

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_b0.Thm_OAI_UniversalTensorSquare_sg615
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [5,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg615 _root_.OAI.UniversalTensorSquare.sg35

end UniversalTensorSquare
end
end OAI
