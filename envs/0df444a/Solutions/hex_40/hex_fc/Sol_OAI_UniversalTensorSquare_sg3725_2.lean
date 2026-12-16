-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3725
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:21:35.973842+00:00
-- url     : https://prove2.me/submissions/4020f75c-c669-4ecc-9de3-a8d69ee65004

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1] [3,3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
