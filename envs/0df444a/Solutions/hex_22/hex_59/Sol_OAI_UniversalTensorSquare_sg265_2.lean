-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg265
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:30:11.969352+00:00
-- url     : https://prove2.me/submissions/5bb1fac2-f536-4a9a-b9ef-b315e4328cb4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_91.hex_ea.Thm_OAI_UniversalTensorSquare_sg2
import Theorems.hex_b4.hex_5b.Thm_OAI_UniversalTensorSquare_sg92

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,1,1,1,1,1] [5,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2 _root_.OAI.UniversalTensorSquare.sg92

end UniversalTensorSquare
end
end OAI
