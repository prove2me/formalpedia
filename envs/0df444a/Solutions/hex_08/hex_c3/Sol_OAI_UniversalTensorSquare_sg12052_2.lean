-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:03.299304+00:00
-- url     : https://prove2.me/submissions/d142061f-4399-4ce9-bdf2-0c0092dc47bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_ab.Thm_OAI_UniversalTensorSquare_sg8682
import Theorems.hex_92.hex_8e.Thm_OAI_UniversalTensorSquare_sg6

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8682 _root_.OAI.UniversalTensorSquare.sg6

end UniversalTensorSquare
end
end OAI
