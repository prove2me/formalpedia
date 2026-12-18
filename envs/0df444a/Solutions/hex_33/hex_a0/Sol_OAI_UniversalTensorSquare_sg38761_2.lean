-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38761
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:49.768157+00:00
-- url     : https://prove2.me/submissions/fd37a260-78aa-4a63-8615-ebc1b9327faf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_4d.Thm_OAI_UniversalTensorSquare_sg20713
import Theorems.hex_df.hex_84.Thm_OAI_UniversalTensorSquare_sg16286

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,8,5,3,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20713 _root_.OAI.UniversalTensorSquare.sg16286

end UniversalTensorSquare
end
end OAI
