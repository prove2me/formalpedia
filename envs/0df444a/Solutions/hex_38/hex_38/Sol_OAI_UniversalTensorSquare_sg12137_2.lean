-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12137
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:03.810617+00:00
-- url     : https://prove2.me/submissions/34edce6c-34ed-4a91-ba84-73b29bef48bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_9c.hex_bf.Thm_OAI_UniversalTensorSquare_sg2049

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [7,5,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg2049

end UniversalTensorSquare
end
end OAI
