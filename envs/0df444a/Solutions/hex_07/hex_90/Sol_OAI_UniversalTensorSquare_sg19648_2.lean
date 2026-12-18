-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg19648
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:55:46.968091+00:00
-- url     : https://prove2.me/submissions/4f7c0a8a-e13a-44ab-9229-68f8d77da5ba

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_24.hex_07.Thm_OAI_UniversalTensorSquare_sg4890
import Theorems.hex_7f.hex_83.Thm_OAI_UniversalTensorSquare_sg2714

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,7,2,2,2,1,1,1,1,1,1,1,1,1,1] [7,7,7,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4890 _root_.OAI.UniversalTensorSquare.sg2714

end UniversalTensorSquare
end
end OAI
