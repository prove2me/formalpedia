-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:59.48508+00:00
-- url     : https://prove2.me/submissions/88201825-3fc3-4568-99a0-07bd2aa11e1a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_ff.Thm_OAI_UniversalTensorSquare_sg33
import Theorems.hex_84.hex_d2.Thm_OAI_UniversalTensorSquare_sg371

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [4,3,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg33 _root_.OAI.UniversalTensorSquare.sg371

end UniversalTensorSquare
end
end OAI
