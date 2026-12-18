-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:12:54.168671+00:00
-- url     : https://prove2.me/submissions/d7302a43-5f0b-4f49-a3f4-241999f7db62

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8f.hex_ba.Thm_OAI_UniversalTensorSquare_sg20516
import Theorems.hex_94.hex_87.Thm_OAI_UniversalTensorSquare_sg17844

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,7,6,6,3,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20516 _root_.OAI.UniversalTensorSquare.sg17844

end UniversalTensorSquare
end
end OAI
