-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:03.186479+00:00
-- url     : https://prove2.me/submissions/0e8cad13-77b0-4d10-a8ba-b24bfe4f8a27

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891
import Theorems.hex_e6.hex_41.Thm_OAI_UniversalTensorSquare_sg1023

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [7,7,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg891 _root_.OAI.UniversalTensorSquare.sg1023

end UniversalTensorSquare
end
end OAI
