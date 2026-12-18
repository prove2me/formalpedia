-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24067
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:44.166324+00:00
-- url     : https://prove2.me/submissions/742e6218-c3eb-49e7-a7f1-824a37904e94

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7f.hex_87.Thm_OAI_UniversalTensorSquare_sg11439
import Theorems.hex_df.hex_76.Thm_OAI_UniversalTensorSquare_sg7240

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,5,5,5,5,4,4] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11439 _root_.OAI.UniversalTensorSquare.sg7240

end UniversalTensorSquare
end
end OAI
