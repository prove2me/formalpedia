-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35714
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:47.915498+00:00
-- url     : https://prove2.me/submissions/33e6c3e1-5850-4f09-8ae3-c2489892b315

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_c9.Thm_OAI_UniversalTensorSquare_sg20538
import Theorems.hex_88.hex_1e.Thm_OAI_UniversalTensorSquare_sg17475

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,7,6,5,5,5,5,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20538 _root_.OAI.UniversalTensorSquare.sg17475

end UniversalTensorSquare
end
end OAI
