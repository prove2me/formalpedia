-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21885
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:23.483156+00:00
-- url     : https://prove2.me/submissions/8aaab425-ab2d-4b52-86d8-eb47a4f84771

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_e3.Thm_OAI_UniversalTensorSquare_sg6410
import Theorems.hex_ae.hex_9d.Thm_OAI_UniversalTensorSquare_sg6800

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,6,5,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6410 _root_.OAI.UniversalTensorSquare.sg6800

end UniversalTensorSquare
end
end OAI
