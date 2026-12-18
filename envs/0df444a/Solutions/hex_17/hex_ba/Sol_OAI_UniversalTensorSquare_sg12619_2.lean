-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12619
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:32.976483+00:00
-- url     : https://prove2.me/submissions/7af4bd77-cad0-46c8-8bcf-fde7ec8088bc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ab.hex_69.Thm_OAI_UniversalTensorSquare_sg4167
import Theorems.hex_7e.hex_df.Thm_OAI_UniversalTensorSquare_sg587

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,5,3,2,1,1,1,1,1,1,1,1] [4,3,3,3,3,3,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4167 _root_.OAI.UniversalTensorSquare.sg587

end UniversalTensorSquare
end
end OAI
