-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9271
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:22.321943+00:00
-- url     : https://prove2.me/submissions/1826950b-dd52-403c-a139-d4b6e585e1d7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_92.hex_a9.Thm_OAI_UniversalTensorSquare_sg2302
import Theorems.hex_71.hex_03.Thm_OAI_UniversalTensorSquare_sg588

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,5,3,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2302 _root_.OAI.UniversalTensorSquare.sg588

end UniversalTensorSquare
end
end OAI
