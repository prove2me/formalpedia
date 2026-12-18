-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9605
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:53.895495+00:00
-- url     : https://prove2.me/submissions/8f403240-d69f-4eaa-ac2e-62a9b00f1bd8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ca.hex_10.Thm_OAI_UniversalTensorSquare_sg1762
import Theorems.hex_fb.hex_7f.Thm_OAI_UniversalTensorSquare_sg1043

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1,1,1,1,1,1,1] [7,4,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1762 _root_.OAI.UniversalTensorSquare.sg1043

end UniversalTensorSquare
end
end OAI
