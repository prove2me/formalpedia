-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26321
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:32:46.031172+00:00
-- url     : https://prove2.me/submissions/459ba8ea-632e-4e2f-8839-91215f096e60

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b0.hex_eb.Thm_OAI_UniversalTensorSquare_sg2224
import Theorems.hex_ab.hex_e0.Thm_OAI_UniversalTensorSquare_sg15535

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2224 _root_.OAI.UniversalTensorSquare.sg15535

end UniversalTensorSquare
end
end OAI
