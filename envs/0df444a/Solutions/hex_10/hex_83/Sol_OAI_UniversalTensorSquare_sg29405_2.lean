-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29405
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:26.838666+00:00
-- url     : https://prove2.me/submissions/f127f27c-2dfe-4aae-8589-5c6eb9276352

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b9.hex_18.Thm_OAI_UniversalTensorSquare_sg8476
import Theorems.hex_88.hex_ae.Thm_OAI_UniversalTensorSquare_sg10214

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,4,3,3,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8476 _root_.OAI.UniversalTensorSquare.sg10214

end UniversalTensorSquare
end
end OAI
