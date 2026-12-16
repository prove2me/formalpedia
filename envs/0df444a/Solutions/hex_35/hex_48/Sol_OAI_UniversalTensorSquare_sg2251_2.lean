-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2251
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:38.86491+00:00
-- url     : https://prove2.me/submissions/cf9fb50d-15c4-4251-8eae-cc65ca72eb7f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_65.hex_08.Thm_OAI_UniversalTensorSquare_sg49
import Theorems.hex_9f.hex_a9.Thm_OAI_UniversalTensorSquare_sg238

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg49 _root_.OAI.UniversalTensorSquare.sg238

end UniversalTensorSquare
end
end OAI
