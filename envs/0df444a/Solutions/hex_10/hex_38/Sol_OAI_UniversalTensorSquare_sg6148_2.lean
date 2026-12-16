-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:41.89148+00:00
-- url     : https://prove2.me/submissions/d9681e48-040e-4f38-8498-9bdf4a85dc23

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_6a.Thm_OAI_UniversalTensorSquare_sg849
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg849 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
