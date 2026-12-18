-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17146
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:37.85835+00:00
-- url     : https://prove2.me/submissions/4a40fc72-efb3-4880-99bf-11cfa48e7507

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_17.hex_a2.Thm_OAI_UniversalTensorSquare_sg8780

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,2,2,2,2,2,2,2,1,1] [11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [6,4] (by decide)) _root_.OAI.UniversalTensorSquare.sg8780

end UniversalTensorSquare
end
end OAI
