-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25792
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:56.083966+00:00
-- url     : https://prove2.me/submissions/425c50fd-73ff-4f1b-be04-456285ecff15

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ea.hex_b2.Thm_OAI_UniversalTensorSquare_sg8430
import Theorems.hex_91.hex_81.Thm_OAI_UniversalTensorSquare_sg10407

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,6,5,5,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8430 _root_.OAI.UniversalTensorSquare.sg10407

end UniversalTensorSquare
end
end OAI
