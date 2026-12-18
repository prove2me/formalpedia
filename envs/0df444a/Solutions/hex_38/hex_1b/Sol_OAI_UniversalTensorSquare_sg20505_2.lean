-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20505
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:30.532458+00:00
-- url     : https://prove2.me/submissions/61e5683f-8630-4fe2-9936-b4e4b3af28b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ff.hex_fe.Thm_OAI_UniversalTensorSquare_sg4834
import Theorems.hex_b6.hex_60.Thm_OAI_UniversalTensorSquare_sg2704

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,7,3,2,2,1,1,1,1,1,1,1,1] [4,4,3,3,3,2,2,2,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4834 _root_.OAI.UniversalTensorSquare.sg2704

end UniversalTensorSquare
end
end OAI
