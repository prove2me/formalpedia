-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3521
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:59.004879+00:00
-- url     : https://prove2.me/submissions/3ae2ef32-21fd-4e5a-b061-b105933aa414

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_03.hex_36.Thm_OAI_UniversalTensorSquare_sg234
import Theorems.hex_8f.hex_7f.Thm_OAI_UniversalTensorSquare_sg235

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg234 _root_.OAI.UniversalTensorSquare.sg235

end UniversalTensorSquare
end
end OAI
