-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37748
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:16:05.546793+00:00
-- url     : https://prove2.me/submissions/562c0f01-fa30-4b5b-9680-590fd424c239

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_cc.Thm_OAI_UniversalTensorSquare_sg20708
import Theorems.hex_61.hex_63.Thm_OAI_UniversalTensorSquare_sg16279

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,6,6,6,6,4,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20708 _root_.OAI.UniversalTensorSquare.sg16279

end UniversalTensorSquare
end
end OAI
