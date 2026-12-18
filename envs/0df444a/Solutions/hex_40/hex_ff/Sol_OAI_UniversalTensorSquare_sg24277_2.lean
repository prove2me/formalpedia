-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24277
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:23.673688+00:00
-- url     : https://prove2.me/submissions/22d1f438-fe91-48bf-be6c-b2c5b35c1a85

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_51.hex_26.Thm_OAI_UniversalTensorSquare_sg8730
import Theorems.hex_92.hex_58.Thm_OAI_UniversalTensorSquare_sg9463

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,7,5,5,4,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8730 _root_.OAI.UniversalTensorSquare.sg9463

end UniversalTensorSquare
end
end OAI
