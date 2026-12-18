-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39970
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:09.366684+00:00
-- url     : https://prove2.me/submissions/85270938-6b55-4ff8-9118-f07d31d1b203

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_cf.Thm_OAI_UniversalTensorSquare_sg20864
import Theorems.hex_31.hex_74.Thm_OAI_UniversalTensorSquare_sg15774

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,8,2,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20864 _root_.OAI.UniversalTensorSquare.sg15774

end UniversalTensorSquare
end
end OAI
