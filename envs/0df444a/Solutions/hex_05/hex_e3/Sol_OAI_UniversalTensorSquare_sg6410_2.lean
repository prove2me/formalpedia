-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6410
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:30:31.862667+00:00
-- url     : https://prove2.me/submissions/3f099892-ff8f-4f93-8ad3-1beb8f670cca

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809
import Theorems.hex_a5.hex_76.Thm_OAI_UniversalTensorSquare_sg586

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1] [3,3,3,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg809 _root_.OAI.UniversalTensorSquare.sg586

end UniversalTensorSquare
end
end OAI
