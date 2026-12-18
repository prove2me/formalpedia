-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg13965
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:56.315878+00:00
-- url     : https://prove2.me/submissions/7b3f5aa4-08ea-4640-9004-28aaedfae75d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_ad.Thm_OAI_UniversalTensorSquare_sg2314
import Theorems.hex_bb.hex_7c.Thm_OAI_UniversalTensorSquare_sg3044

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2314 _root_.OAI.UniversalTensorSquare.sg3044

end UniversalTensorSquare
end
end OAI
