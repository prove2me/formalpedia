-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25636
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:26.011277+00:00
-- url     : https://prove2.me/submissions/733f282a-7f9f-4009-acab-14b7edc6a023

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_62.hex_13.Thm_OAI_UniversalTensorSquare_sg8500
import Theorems.hex_02.hex_88.Thm_OAI_UniversalTensorSquare_sg10287

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,6,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8500 _root_.OAI.UniversalTensorSquare.sg10287

end UniversalTensorSquare
end
end OAI
