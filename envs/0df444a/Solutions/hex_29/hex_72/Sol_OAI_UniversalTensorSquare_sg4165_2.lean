-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4165
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:24.74658+00:00
-- url     : https://prove2.me/submissions/4beb3a32-1254-4b3f-bec0-e69c4b8317df

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_97.Thm_OAI_UniversalTensorSquare_sg451
import Theorems.hex_67.hex_ee.Thm_OAI_UniversalTensorSquare_sg202

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg451 _root_.OAI.UniversalTensorSquare.sg202

end UniversalTensorSquare
end
end OAI
