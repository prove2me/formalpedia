-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2057
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:36.157053+00:00
-- url     : https://prove2.me/submissions/6e512e48-5c2f-448b-aefe-7535e09ecbfe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_9a.hex_bf.Thm_OAI_UniversalTensorSquare_sg34
import Theorems.hex_53.hex_06.Thm_OAI_UniversalTensorSquare_sg373

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,1,1,1,1,1,1] [4,4,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg34 _root_.OAI.UniversalTensorSquare.sg373

end UniversalTensorSquare
end
end OAI
