-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10624
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:48:52.410098+00:00
-- url     : https://prove2.me/submissions/3aad174c-0219-4bf4-a36b-d735785e0a49

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_91.Thm_OAI_UniversalTensorSquare_sg1750
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,1,1,1,1,1,1,1,1,1,1] [5,4,3,3,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1750 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
