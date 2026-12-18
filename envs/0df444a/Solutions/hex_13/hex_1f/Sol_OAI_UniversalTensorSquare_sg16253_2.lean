-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg16253
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:11.857534+00:00
-- url     : https://prove2.me/submissions/3a83c92c-8c5a-4f85-99c9-11e39858024e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5f.hex_fb.Thm_OAI_UniversalTensorSquare_sg3554
import Theorems.hex_c7.hex_03.Thm_OAI_UniversalTensorSquare_sg4321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [6,6,6,5,5,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3554 _root_.OAI.UniversalTensorSquare.sg4321

end UniversalTensorSquare
end
end OAI
