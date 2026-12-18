-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10268
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:42.439843+00:00
-- url     : https://prove2.me/submissions/e20b87f0-d5fd-4995-8324-016c44c362af

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ac.hex_fb.Thm_OAI_UniversalTensorSquare_sg1330
import Theorems.hex_f5.hex_df.Thm_OAI_UniversalTensorSquare_sg1342

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1330 _root_.OAI.UniversalTensorSquare.sg1342

end UniversalTensorSquare
end
end OAI
