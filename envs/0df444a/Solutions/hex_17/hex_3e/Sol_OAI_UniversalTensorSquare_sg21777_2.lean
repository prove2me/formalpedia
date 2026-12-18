-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21777
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:57:08.081149+00:00
-- url     : https://prove2.me/submissions/1b0aa7d4-ee55-4a41-82c3-617ac525a210

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_26.hex_af.Thm_OAI_UniversalTensorSquare_sg6418
import Theorems.hex_e5.hex_ca.Thm_OAI_UniversalTensorSquare_sg6772

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,7,5,4,4,4,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6418 _root_.OAI.UniversalTensorSquare.sg6772

end UniversalTensorSquare
end
end OAI
