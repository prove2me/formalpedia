-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32916
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:54.999241+00:00
-- url     : https://prove2.me/submissions/4ee1407d-f221-4d7f-ac2c-ed1eb0198443

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_49.hex_9f.Thm_OAI_UniversalTensorSquare_sg17268

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,5,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17268

end UniversalTensorSquare
end
end OAI
