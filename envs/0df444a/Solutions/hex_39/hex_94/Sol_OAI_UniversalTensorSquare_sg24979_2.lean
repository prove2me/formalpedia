-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24979
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:59.660605+00:00
-- url     : https://prove2.me/submissions/b8d150bb-10d1-4aa3-856e-d0800c68bc28

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_67.hex_34.Thm_OAI_UniversalTensorSquare_sg7781
import Theorems.hex_d6.hex_76.Thm_OAI_UniversalTensorSquare_sg11251

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,7,6,4,4,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg7781 _root_.OAI.UniversalTensorSquare.sg11251

end UniversalTensorSquare
end
end OAI
