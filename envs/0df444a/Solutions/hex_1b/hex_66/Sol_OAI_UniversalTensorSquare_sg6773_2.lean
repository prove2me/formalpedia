-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6773
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:32:54.124436+00:00
-- url     : https://prove2.me/submissions/609c8c1c-77ac-45e1-b889-6a08c0d35aa3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588
import Theorems.hex_5d.hex_69.Thm_OAI_UniversalTensorSquare_sg1416

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [4,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg588 _root_.OAI.UniversalTensorSquare.sg1416

end UniversalTensorSquare
end
end OAI
