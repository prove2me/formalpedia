-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12317
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:33.039468+00:00
-- url     : https://prove2.me/submissions/4762d3aa-5c8a-4922-8262-bf9bb7b18d85

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fc.hex_03.Thm_OAI_UniversalTensorSquare_sg5283
import Theorems.hex_97.hex_65.Thm_OAI_UniversalTensorSquare_sg103

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [10,3,3,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5283 _root_.OAI.UniversalTensorSquare.sg103

end UniversalTensorSquare
end
end OAI
