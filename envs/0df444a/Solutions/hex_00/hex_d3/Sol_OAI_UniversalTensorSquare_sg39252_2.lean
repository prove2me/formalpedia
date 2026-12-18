-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39252
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:57.07978+00:00
-- url     : https://prove2.me/submissions/deb89a54-0cc6-416b-8017-89a2d5b17369

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_ff.hex_7e.Thm_OAI_UniversalTensorSquare_sg17736

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,8,6,6,6,3,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17736

end UniversalTensorSquare
end
end OAI
