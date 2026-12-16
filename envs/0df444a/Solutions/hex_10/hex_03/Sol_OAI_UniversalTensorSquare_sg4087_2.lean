-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4087
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:23.002742+00:00
-- url     : https://prove2.me/submissions/95bceb7f-e51f-479b-91f3-f5a5361d30bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f7.hex_de.Thm_OAI_UniversalTensorSquare_sg295
import Theorems.hex_e3.hex_77.Thm_OAI_UniversalTensorSquare_sg269

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,2,1,1] [6,2,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg295 _root_.OAI.UniversalTensorSquare.sg269

end UniversalTensorSquare
end
end OAI
