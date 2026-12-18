-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25606
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:46.336395+00:00
-- url     : https://prove2.me/submissions/04995f3a-fca1-4f1b-bff9-9684974a2350

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg8867
import Theorems.hex_53.hex_3b.Thm_OAI_UniversalTensorSquare_sg9108

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,6,4,4,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8867 _root_.OAI.UniversalTensorSquare.sg9108

end UniversalTensorSquare
end
end OAI
