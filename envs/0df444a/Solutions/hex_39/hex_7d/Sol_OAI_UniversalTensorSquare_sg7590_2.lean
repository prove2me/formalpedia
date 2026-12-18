-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7590
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:42:22.210205+00:00
-- url     : https://prove2.me/submissions/dc051bbf-011f-4913-b470-380a2ac3f664

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891
import Theorems.hex_46.hex_fb.Thm_OAI_UniversalTensorSquare_sg1008

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,1,1,1,1,1,1,1,1,1] [5,5,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg891 _root_.OAI.UniversalTensorSquare.sg1008

end UniversalTensorSquare
end
end OAI
