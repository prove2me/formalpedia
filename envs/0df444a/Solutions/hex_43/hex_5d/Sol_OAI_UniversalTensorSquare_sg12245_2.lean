-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12245
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:59.664316+00:00
-- url     : https://prove2.me/submissions/31fe8247-a357-4564-8d0a-ece324f25366

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_ff.Thm_OAI_UniversalTensorSquare_sg2586
import Theorems.hex_37.hex_51.Thm_OAI_UniversalTensorSquare_sg771

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [8,5,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2586 _root_.OAI.UniversalTensorSquare.sg771

end UniversalTensorSquare
end
end OAI
