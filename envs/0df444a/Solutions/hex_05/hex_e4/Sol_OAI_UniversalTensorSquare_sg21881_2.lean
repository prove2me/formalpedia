-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21881
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:56.920766+00:00
-- url     : https://prove2.me/submissions/4ccdec56-b112-43ff-a57b-9e37561dd33d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_71.hex_fd.Thm_OAI_UniversalTensorSquare_sg6409
import Theorems.hex_ae.hex_9d.Thm_OAI_UniversalTensorSquare_sg6800

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,7,6,4,3,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6409 _root_.OAI.UniversalTensorSquare.sg6800

end UniversalTensorSquare
end
end OAI
