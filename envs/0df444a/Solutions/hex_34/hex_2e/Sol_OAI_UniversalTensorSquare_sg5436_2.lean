-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5436
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:53.57407+00:00
-- url     : https://prove2.me/submissions/e8fee8e6-b254-4a5b-95ec-555604fb67a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_17.hex_fd.Thm_OAI_UniversalTensorSquare_sg334
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,1,1,1,1,1,1,1] [5,3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg334 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
