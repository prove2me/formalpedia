-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37121
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:26.858972+00:00
-- url     : https://prove2.me/submissions/2b368a2e-2298-4c6c-932a-48c5f0a75785

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_dc.Thm_OAI_UniversalTensorSquare_sg20742
import Theorems.hex_37.hex_13.Thm_OAI_UniversalTensorSquare_sg16389

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,9,6,6,5,4,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20742 _root_.OAI.UniversalTensorSquare.sg16389

end UniversalTensorSquare
end
end OAI
