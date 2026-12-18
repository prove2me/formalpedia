-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8525
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:49:46.482622+00:00
-- url     : https://prove2.me/submissions/1fd6a823-a024-4b25-865c-edc8e4515607

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998
import Theorems.hex_ee.hex_d8.Thm_OAI_UniversalTensorSquare_sg1327

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1,1] [3,3,2,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg998 _root_.OAI.UniversalTensorSquare.sg1327

end UniversalTensorSquare
end
end OAI
