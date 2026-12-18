-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg27822
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:59:45.03575+00:00
-- url     : https://prove2.me/submissions/fa32e013-9861-44df-b678-b361d918c892

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_69.hex_a6.Thm_OAI_UniversalTensorSquare_sg8721
import Theorems.hex_4c.hex_56.Thm_OAI_UniversalTensorSquare_sg9594

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,4,4,4,3,3,2,2,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8721 _root_.OAI.UniversalTensorSquare.sg9594

end UniversalTensorSquare
end
end OAI
