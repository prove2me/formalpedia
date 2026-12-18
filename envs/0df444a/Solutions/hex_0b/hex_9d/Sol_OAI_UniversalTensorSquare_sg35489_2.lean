-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35489
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:14.72736+00:00
-- url     : https://prove2.me/submissions/c185babb-4756-4c6b-9a2c-ada9f7c3bfba

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7f.hex_25.Thm_OAI_UniversalTensorSquare_sg20658
import Theorems.hex_ee.hex_4d.Thm_OAI_UniversalTensorSquare_sg16697

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,6,6,6,5,5,5,4,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20658 _root_.OAI.UniversalTensorSquare.sg16697

end UniversalTensorSquare
end
end OAI
