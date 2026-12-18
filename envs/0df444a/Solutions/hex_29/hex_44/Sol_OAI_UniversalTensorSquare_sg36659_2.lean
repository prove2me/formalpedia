-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36659
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:14:21.496505+00:00
-- url     : https://prove2.me/submissions/f0a2a570-19b0-430e-abcf-b15f42880433

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_31.Thm_OAI_UniversalTensorSquare_sg19624
import Theorems.hex_b5.hex_fa.Thm_OAI_UniversalTensorSquare_sg19115

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,6,6,5,5,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19624 _root_.OAI.UniversalTensorSquare.sg19115

end UniversalTensorSquare
end
end OAI
