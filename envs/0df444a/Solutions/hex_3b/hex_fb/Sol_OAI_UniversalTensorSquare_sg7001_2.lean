-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:06.938554+00:00
-- url     : https://prove2.me/submissions/c51f2278-e70e-4bd9-8a24-2aea88d2be0f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999
import Theorems.hex_73.hex_44.Thm_OAI_UniversalTensorSquare_sg1016

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [6,6,4,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg999 _root_.OAI.UniversalTensorSquare.sg1016

end UniversalTensorSquare
end
end OAI
